import GWBasic.Proofs.Text.Expression.Radix.Advance

namespace GWBasic.Proofs.Text.Expression.Radix

open Interactive
open Interactive.Entry.Flow (packed head)
open Interactive.Entry.Flow.Expression.Radix (Base small Acc Decoded)
open Statement (Cursor)
open Spec (Code Token spaces)
open Control (Tokens)
open Core AArch64
open Interactive.Entry (Frame get_put splitGas leading)
open Interactive.Entry.Packed (Holds)
open Interactive.Entry.Scan.Extended (exec more)
open Interactive.Entry.Scan.Extended.Flow.Expression.Radix (choose accumulate word)
open Kraken.AArch64 (XReg)
open Control.Reference (keep)
open Interactive.Entry.Scan.Extended.Flow.Expression.Radix.Base (test acc finishPC)

variable {xs : Code} {cs : List Char} {c : Char} {base : Base} {n : Nat} {s t : CPU.State}
  {gas last need : Nat} {pc : Int64}

/-! At the lexical boundary the assembly either already left on a blank
or rejects the first non-digit. Both exits preserve the next operand. -/

abbrev regs : List XReg := [.X0,.X1,.X4,.X8,.X17,.X20,.X22,.X23,.X27,.X30]

def endpoint (base : Base) (v : Nat) : Int64 :=
  if v < base.limit then textpc%L.atomEnd else textpc%L.overflow

def Outcome (last need : Nat) (base : Base) (v : Nat) (xs : Code) (s : CPU.State)
    (trace : Block.Trace) : Prop :=
  ∃ g t, need ≤ g ∧ trace = exec g (endpoint base v) t ∧ Frame s t regs ∧
    (v < base.limit → Cursor last (packed (spaces xs)) t ∧ Holds t (.integer v.toInt16))

theorem Outcome.pre {v : Nat} {trace : Block.Trace} (fr : Frame s t regs)
    (h : Outcome last need base v xs t trace) : Outcome last need base v xs s trace := by
  obtain ⟨g,u,le,eq,f,k⟩ := h
  exact ⟨g,u,le,eq,fr.trans f,k⟩

private theorem terminal (span : Span base [] xs) (valid : Tokens xs)
    (cur : Cursor last (packed (spaces xs)) s) (a : Acc base n s) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+16) (resumePC base xs) s = exec g (finishPC base) t ∧
      Frame s t [.X22] := by
  rw [resumePC]
  split
  · rename_i h
    have same : finishPC base = textpc%L.basedEnd := by
      cases base <;> first | exact False.elim (h.1 rfl) | rfl
    rw [same]
    exact ⟨_,_,by omega,rfl,.refl⟩
  · rename_i h
    have trim : final base xs = spaces xs := by
      unfold final
      split
      · rfl
      rename_i ne
      cases xs with
      | nil => rfl
      | cons t xs =>
        have plain : t ≠ .char ' ' := by intro e;subst t;exact h ⟨ne,rfl⟩
        simp [spaces,plain]
    have stop := span.stop valid
    rw [trim] at stop
    obtain ⟨g,t,le,path,fr,_⟩ := choose (ch := head (spaces xs)) cur.head a.ready gas
    simp only [stop,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at path
    exact ⟨g,t,le,path,fr⟩

theorem finish (span : Span base [] xs) (valid : Tokens xs)
    (cur : Cursor last (packed (spaces xs)) s) (a : Acc base n s) (fit : n < base.limit)
    (lo : need+25 ≤ gas) :
    Outcome last need base n xs s (exec gas (resumePC base xs) s) := by
  obtain ⟨g,rfl⟩ := splitGas gas 16
  obtain ⟨j,t,le,path,fr⟩ := terminal span valid cur a g
  obtain ⟨k,rfl⟩ := splitGas j 9
  obtain ⟨l,u,ge,word,fu,held⟩ := signed (a.keep fr) fit k
  unfold Outcome endpoint
  rw [ite_eq_left fit]
  exact ⟨l,u,by omega,path.trans word,(fr.weaken (by decide)).trans (fu.weaken (by decide)),
    fun _ => ⟨keep (keep cur fr) fu,held⟩⟩

/-! Run the digit loop with a natural-number accumulator. Overflow is
reported on the first invalid update, even if more digits follow. -/

def price (cs : List Char) (xs : Code) :=
  25 + 36 * cs.length + (if cs.isEmpty then 0 else leading (packed xs)*5)

def Loop (base : Base) (cs : List Char) (xs : Code) (last need : Nat) :=
  ∀ {s n gas}, Acc base n s → n < base.limit → Cursor last (packed (spaces (seq cs xs))) s →
    need + price cs xs ≤ gas →
    Outcome last need base (value base n cs) xs s (exec gas (resumePC base (seq cs xs)) s)

theorem one {d : Nat} (span : Span base (c::cs) xs) (valid : Tokens (seq (c::cs) xs))
    (cur : Cursor last (packed (seq (c::cs) xs)) s) (a : Acc base n s) (fit : n < base.limit)
    (test : Spec.Parser.digit base.radix (.char c) = some d) (small : d < base.radix)
    (decoded : Decoded base s d) (ih : Loop base cs xs last need)
    (lo : need + 25 + 36 * cs.length + leading (packed xs)*5 + 20 ≤ gas) :
    Outcome last need base (value base n (c::cs)) xs s (exec gas (acc base) s) := by
  obtain ⟨j,rfl⟩ := splitGas gas 8
  obtain ⟨g,t,le,path,fr,next⟩ := accumulate a fit decoded small j
  rw [value,test,Option.getD_some,path]
  apply Outcome.pre (fr.weaken (by decide))
  by_cases ok : n*base.radix+d < base.limit
  case neg =>
    have bad : ¬value base (n*base.radix+d) cs < base.limit :=
      fun h => ok (Nat.lt_of_le_of_lt span.tail.bound h)
    rw [ite_eq_right ok]
    unfold Outcome endpoint
    rw [ite_eq_right bad]
    exact ⟨g,t,by omega,rfl,.refl,fun h => False.elim (bad h)⟩
  rw [ite_eq_left ok]
  have pay : need + price cs xs + 12 + leading (packed (seq cs xs))*5 ≤ g := by
    cases cs with
    | nil =>
      change need + price [] xs + 12 + leading (packed xs)*5 ≤ g
      simp only [price,List.isEmpty_nil,↓reduceIte];omega
    | cons d cs =>
      rw [span.tail.cost]
      simp only [price,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte];omega
  obtain ⟨k,rfl⟩ : ∃ k, g = k+12+leading (packed (seq cs xs))*5 :=
    ⟨g-(12+leading (packed (seq cs xs))*5),by omega⟩
  have tokens : Tokens (seq cs xs) := valid.tail
  have before : Cursor last (c.toNat.toUInt8::packed (seq cs xs)) t := keep cur fr
  obtain ⟨l,u,ge,run,fu,here⟩ := advance base before tokens k
  rw [run]
  exact Outcome.pre (fu.weaken (by decide)) (ih (next.keep fu) ok here (by omega))

theorem loop (span : Span base cs xs) (valid : Tokens (seq cs xs)) : Loop base cs xs last need := by
  induction cs with
  | nil =>
    intro s n gas a fit cur lo
    exact finish span valid cur a fit (by unfold price at lo;omega)
  | cons c cs ih =>
    intro s n gas a fit cur lo
    obtain ⟨d,test,digit,small⟩ := span.first
    rw [span.noSpace] at cur
    rw [span.back]
    simp only [price,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.length_cons] at lo
    obtain ⟨j,rfl⟩ := splitGas gas 16
    obtain ⟨g,t,le,path,fr,has⟩ := choose (ch := head (seq (c::cs) xs)) cur.head a.ready j
    rw [digit,Option.isSome_some,ite_eq_left rfl] at path
    rw [path]
    exact Outcome.pre (fr.weaken (by decide))
      (one span valid (keep cur fr) (a.keep fr) fit test small (has _ digit) (ih span.tail valid.tail)
        (by omega))

/-! Enter the loop from either a hexadecimal/octal tag or a raw digit. -/

open Interactive.Entry (compared_eq get_compared)
open Interactive.Entry.Flow.Expression.Radix (decimalDigit)
open Interactive.Entry.Packed (widen_nat)
open Temps (Init)

variable {x : Token}

private theorem selectBase (cur : Cursor last (packed (x::xs)) s)
    (tag : prefixed base x) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+4) textpc%L.based s = exec g textpc%L.skipBase t ∧
      Frame s t [.X8] ∧ base.ready t := by
  rw [more (textstep%L.based _),more (textstep%L.based_4 _),more (textstep%L.based_8 _)]
  rcases tag with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [ite_eq_right (by simp [compared_eq, get_put, cur.head];rfl), more (textstep%L.based_12 _)]
    refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · intro _; simp [get_put]; rfl
  · rw [ite_eq_left (by simp [compared_eq, get_put, cur.head]; change ¬CPU.widen 11 = 12#64; decide)]
    refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · intro _; simp [get_compared, get_put]; rfl

theorem Span.taggedRun (span : Span base cs xs) (tag : prefixed base x)
    (valid : Tokens (seq cs xs)) (cur : Cursor last (packed (x::seq cs xs)) s) (init : Init s)
    (lo : need+41+36*cs.length+leading (packed xs)*5 ≤ gas) :
    Outcome last need base (value base 0 cs) xs s (exec gas textpc%L.based s) := by
  obtain ⟨j,rfl⟩ := splitGas gas 4
  obtain ⟨g,t,le,path,fr,kind⟩ := selectBase cur tag j
  have a : Acc base 0 t := ⟨kind,(fr.reg _ (by decide)).trans init.width,
    (fr.reg _ (by decide)).trans init.sign,(fr.reg _ (by decide)).trans init.mantissa⟩
  have pay : need + price cs xs + 12 + leading (packed (seq cs xs))*5 ≤ g := by
    cases cs with
    | nil => simp only [price,seq,List.map_nil,List.nil_append,List.isEmpty_nil,↓reduceIte];omega
    | cons c cs =>
      rw [span.cost]
      simp only [price,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte];omega
  obtain ⟨k,rfl⟩ : ∃ k, g = k+12+leading (packed (seq cs xs))*5 :=
    ⟨g-(12+leading (packed (seq cs xs))*5),by omega⟩
  have before : Cursor last (head (x::seq cs xs)::packed (seq cs xs)) t := by
    rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact keep cur fr
  obtain ⟨l,u,ge,run,fu,here⟩ := initialFetch.run before valid k
  have pc : resumePC base (seq cs xs) =
      (if head (seq cs xs) = 32 then textpc%L.basedEnd else textpc%L.firstBasedDigit) := by
    rcases tag with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [resumePC,test]
  rw [←pc] at run
  rw [path,run]
  have fit : 0 < base.limit := by cases base <;>decide
  exact Outcome.pre ((fr.weaken (by decide)).trans (fu.weaken (by decide)))
    (loop span valid (a.keep fu) fit here (by omega))

theorem Span.plainRun (span : Span .decimal (c::cs) xs) (valid : Tokens (seq (c::cs) xs))
    (cur : Cursor last (packed (seq (c::cs) xs)) s) (init : Init s)
    (lo : need+45+36*cs.length+leading (packed xs)*5 ≤ gas) :
    Outcome last need .decimal (value .decimal 0 (c::cs)) xs s (exec gas textpc%L.integerDigit s) := by
  obtain ⟨d,test,digit,small⟩ := span.first
  have a : Acc .decimal 0 s := ⟨fun ne => False.elim (ne rfl),init.width,init.sign,init.mantissa⟩
  have decoded : Decoded .decimal s d := by
    rw [decimalDigit] at digit
    split at digit
    · rename_i h
      cases digit
      rw [Decoded,ite_eq_left rfl,cur.head,widen_nat]
      change BitVec.ofNat 64 (head (seq (c::cs) xs)).toNat = _
      rw [Nat.add_sub_of_le h.1]
    · contradiction
  exact one span valid cur a (by decide) test small decoded (loop span.tail valid.tail) (by omega)

end GWBasic.Proofs.Text.Expression.Radix
