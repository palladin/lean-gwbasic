import GWBasic.Proofs.Text.Expression.Builtin.Val.Based
import GWBasic.Proofs.Text.Expression.Builtin.Val.Numeric
import GWBasic.Proofs.Text.Expression.Builtin.Val.Sign

namespace GWBasic.Proofs.Text.Expression.Builtin.Val

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas compared get_compared compared_eq)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At)
open Spec (Value)
open Interactive.Entry.Reader (chars char_code)

variable {s t r : CPU.State} {gas need n j k p : Nat} {m u : MachineState} {rs : List XReg}
  {d e : MachineData} {i : Word} {v : Value} {x : String} {bs tail : List UInt8} {b : UInt8}
  {neg : Bool}

/-! An H selects hexadecimal. O and an omitted prefix select octal, with either letter case accepted. -/

def isH (b : UInt8) := (Char.ofNat b.toNat).toUpper == 'H'
def isO (b : UInt8) := (Char.ofNat b.toNat).toUpper == 'O'

def baseOf (b : UInt8) : Nat := if isH b then 16 else 8
def headerPC (b : UInt8) : Int64 := if isH b || isO b then textpc%L.valueSkip else textpc%L.valueBased

theorem select (byte : s.get .X0 = CPU.widen b) (data : Acc s 8 0) :
    ∃ t, Path 6 textpc%L.valueRadix_32 s (headerPC b) t ∧ Frame s t [.X0,.X8] ∧
      Acc t (baseOf b) 0 := by
  have p := steps% L.valueRadix_32 .. L.valueRadix_40 from s
  have eq : (CPU.widen b ||| 32) = 111 ↔ isO b :=
    (by decide +kernel : ∀ b : UInt8, (CPU.widen b ||| 32) = 111 ↔ isO b) b
  have he : (CPU.widen b ||| 32) = 104 ↔ isH b :=
    (by decide +kernel : ∀ b : UInt8, (CPU.widen b ||| 32) = 104 ↔ isH b) b
  simp only [compared_eq,get_put,ite_true,byte,beq_iff_eq,eq] at p
  by_cases oct : isO b
  · have no : isH b = false := Bool.eq_false_iff.mpr (fun x => by
      have := (eq.mpr oct).symm.trans (he.mpr x);contradiction)
    rw [ite_eq_left oct] at p
    simp only [headerPC,baseOf,oct,no,Bool.false_or,ite_true,Bool.false_eq_true,ite_false]
    exact ⟨_,p.extend (by decide),(Frame.refl.put (by decide)).cmp,
      data.keep ((Frame.refl.put (rs:=[.X0]) (by decide)).cmp)⟩
  rw [ite_eq_right oct] at p
  have q := extendStep (extendStep p (textstep%L.valueRadix_44 _)) (textstep%L.valueRadix_48 _)
  simp only [compared_eq,get_compared,get_put,ite_true,Bool.not_eq_true',← Bool.not_eq_true,beq_iff_eq,he] at q
  by_cases hex : isH b
  · rw [ite_eq_right (fun h => h hex)] at q
    have r := extendStep q (textstep%L.valueRadix_52 _)
    simp only [headerPC,baseOf,hex,Bool.true_or,ite_true]
    refine ⟨_,r,?_,Or.inr rfl,?_,by decide,?_,?_,?_⟩
    · keep_registers
    all_goals simp [get_put,get_compared,data.tag,data.num,data.sign]
  · rw [ite_eq_left hex] at q
    simp [headerPC,baseOf,hex,oct]
    exact ⟨_,q.extend (by decide),((Frame.refl.put (by decide)).cmp).cmp,
      data.keep (((Frame.refl.put (rs:=[.X0]) (by decide)).cmp).cmp)⟩

theorem selected (h : At n (headerPC (bs.headD 0)) s m) (data : Acc s (baseOf (bs.headD 0)) 0)
    (src : Remaining s j bs) (fuel : need+16*bs.length+17 ≤ gas) :
    Parsed n need gas s m false (Spec.Expression.valRadix (chars bs)) := by
  rw [source]
  cases bs with
  | nil => exact based [] h data src (by omega)
  | cons b bs =>
    rw [List.length_cons] at fuel
    by_cases hex : isH b
    · simp [headerPC,baseOf,header,isH,isO,show (Char.ofNat b.toNat).toUpper == 'H' from hex] at h data ⊢
      obtain ⟨k,rfl⟩ := splitGas gas 1
      obtain ⟨t,u,fr,last,next,ku,eq⟩ := advance h src k
      exact (based bs last (data.keep fr) next (gas:=k) (by omega)).pre (.frame fr) ku eq
    by_cases oct : isO b
    · unfold isO at oct;unfold isH at hex
      simp [headerPC,baseOf,header,isH,isO,hex,oct] at h data ⊢
      obtain ⟨k,rfl⟩ := splitGas gas 1
      obtain ⟨t,u,fr,last,next,ku,eq⟩ := advance h src k
      exact (based bs last (data.keep fr) next (gas:=k) (by omega)).pre (.frame fr) ku eq
    unfold isO at oct;unfold isH at hex
    simp [headerPC,baseOf,header,isH,isO,hex,oct] at h data ⊢
    exact based (b::bs) h data src (by simp;omega)

/-! A radix prefix is accepted only before a decimal sign. Otherwise the result is zero. -/

section
variable {a : Nat}

theorem radix (h : At n textpc%L.valueRadix_4 s m)
    (buf : InputAt s 0 (38::bs)) (clean : 32 ∉ bs)
    (fuel : need+16*bs.length+30 ≤ gas) :
    Parsed n need gas s m false (Spec.Expression.valRadix (chars bs)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 6
  have p := steps% L.valueRadix_4 .. L.valueRadix_24 from s
  simp only [get_put,reduceCtorEq,ite_false] at p
  obtain ⟨g,y,le,hy,ky,ey⟩ := h.walk p k
  let z := (((((s.put .X15 2).put .X17 0).put .X14 0).put .X23 0).put .X8 8).put .X2 (s.get .X2+1)
  have fz : Frame s z [.X15,.X17,.X14,.X23,.X8,.X2] := by unfold z;keep_registers
  have rem : Remaining z 1 bs := by
    have := buf.size
    rw [List.length_cons] at this
    refine ⟨by omega,((bytesAt.cons.mp buf.data).2).same fz.mem,?_,clean⟩
    simp [z,get_put,buf.pos]
  have data : Acc z 8 0 := by
    refine ⟨Or.inl rfl,?_,by decide,?_,?_,?_⟩
    all_goals simp [z,get_put]
  have fit := rem.bound
  obtain ⟨j,rfl⟩ := splitGas g 7
  obtain ⟨a,ha,ka,ea⟩ := Binary.lowLoad (reg:=.X0) hy rem.index (by decide) rem.first (j+6)
  let q := z.put .X0 (CPU.widen (bs.headD 0))
  have fq : Frame z q [.X0] := Frame.refl.put (by decide)
  obtain ⟨t,path,ft,result⟩ := select (s:=q) (b:=bs.headD 0) (by rw [get_put,ite_eq_left rfl]) (data.keep fq)
  obtain ⟨l,u,left,last,ku,eu⟩ := ha.walk path j
  have saved := (Memory.frame fz).trans ((Memory.frame fq).trans (.frame ft))
  exact (selected last result ((rem.keep fq).keep ft) (gas:=l) (by omega)).pre
    saved (ky.trans (ka.trans ku)) (ey.trans (ea.trans eu))

def parse (neg : Bool) (j : Nat) (bs : List UInt8) : Spec.Action Value :=
  if j = 0 ∧ bs.headD 0 = 38 then Spec.Expression.valRadix (chars bs.tail) else decimal neg bs

theorem dispatch (h : At n textpc%L.valueDigit s m)
    (buf : InputAt s j bs) (clean : 32 ∉ bs) (signed : j = 0 → neg = false)
    (fuel : need+786442 ≤ gas) :
    Parsed n need gas s m neg (parse neg j bs) := by
  have p := steps% L.valueDigit .. L.valueDigit_12 from s
  let q := compared ((s.put .X7 65533).put .X3 63600) .X1 38
  have fq : Frame s q [.X7,.X3] := ((Frame.refl.put (by decide)).put (by decide)).cmp
  have amp : q.equal = true ↔ bs.headD 0 = 38 := by
    unfold q
    simp only [compared_eq,get_put,reduceCtorEq,ite_false,beq_iff_eq,buf.head]
    exact (by decide +kernel : ∀ b : UInt8, CPU.widen b = 38 ↔ b = 38) _
  obtain ⟨k,rfl⟩ := splitGas gas 4
  obtain ⟨g,a,le,ha,ka,ea⟩ := h.walk p k
  refine Parsed.pre (j:=g) ?_ (.frame fq) ka ea
  have ready := buf.keep fq
  by_cases eq : bs.headD 0 = 38
  · rw [ite_eq_left (amp.mpr eq)] at ha
    obtain ⟨l,rfl⟩ := splitGas g 1
    obtain ⟨u,last,ku,eu⟩ := ha.branch true .X2 "valueZero" textpc%L.valueZero l
    refine Parsed.pre (j:=l) ?_ (.frame (Frame.refl (rs:=[]))) ku eu
    have fit := ready.size
    rw [ready.pos] at last
    cases bs with
    | nil => exact False.elim ((by decide : (0:UInt8) ≠ 38) eq)
    | cons b bs =>
      change b = 38 at eq
      subst b
      by_cases skip : j = 0
      · subst j
        rw [ite_eq_right (by decide)] at last
        rw [parse,ite_eq_left ⟨rfl,rfl⟩,signed rfl]
        rw [List.length_cons] at fit
        exact radix (bs:=bs) last ready (fun e => clean (List.mem_cons_of_mem _ e)) (by omega)
      · have nz : BitVec.ofNat 64 j ≠ 0#64 := by
          rw [ne_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat];change _ ≠ 0;omega
        rw [ite_eq_left (by simp [Control.ZeroBranch.take,nz])] at last
        rw [parse,ite_eq_right (fun p => skip p.1)]
        have no : decimal neg (38::bs) = pure (.integer 0) := by cases neg <;> rfl
        rw [no]
        exact zero last neg (by omega)
  rw [ite_eq_right (mt amp.mp eq)] at ha
  rw [parse,ite_eq_right (fun p => eq p.2)]
  exact numeric ha ready (by simp [q,get_compared,get_put]) (by simp [q,get_compared,get_put]) (by omega)

end

/-! Relate the filtered byte sequence, optional decimal sign and radix choice to the independent VAL definition. -/

abbrev clean (x : String) := (Variables.chars x).filter takeByte

theorem noSpace (x : String) : 32 ∉ digits (clean x) := by
  intro mem
  have res := List.mem_of_mem_drop mem
  exact (takeByte_iff _ |>.mp (List.mem_filter.mp res).2).1 rfl

theorem unsignedSign (bs : List UInt8) (eq : firstIndex bs = 0) : minus bs = false := by
  unfold firstIndex at eq
  split at eq
  · contradiction
  · rename_i h
    exact Bool.eq_false_iff.mpr (fun bad => h (.inl (beq_iff_eq.mp bad)))

theorem parsedText (h : StringAt d i x) :
    Spec.Expression.val x = parse (minus (clean x)) (firstIndex (clean x)) (digits (clean x)) := by
  unfold Spec.Expression.val
  rw [←filtered h]
  rw [show (Variables.chars x).filter takeByte = clean x from rfl]
  cases input : clean x with
  | nil => rfl
  | cons b bs =>
    rw [show chars (b::bs) = Char.ofNat b.toNat :: chars bs from rfl]
    by_cases amp : b = 38
    · subst b;rfl
    by_cases sub : b = 45
    · subst b;rfl
    by_cases plus : b = 43
    · subst b;rfl
    have ne (q : UInt8) (e : b ≠ q) : Char.ofNat b.toNat ≠ Char.ofNat q.toNat := by
      intro eq
      have := congrArg Char.toNat eq
      rw [char_code,char_code] at this
      exact e (UInt8.toNat_inj.mp this)
    have h₁ : Char.ofNat b.toNat ≠ '&' := ne 38 amp
    have h₂ : Char.ofNat b.toNat ≠ '-' := ne 45 sub
    have h₃ : Char.ofNat b.toNat ≠ '+' := ne 43 plus
    have off : firstIndex (b::bs) = 0 := by
      rw [firstIndex,ite_eq_right (fun h => h.elim sub plus)]
    rw [parse,digits,off,List.drop_zero,ite_eq_right (fun h => amp h.2),unsignedSign _ off]
    dsimp only
    split
    · rename_i eq;exact False.elim (h₁ (List.cons.inj eq).1)
    have step : (match Char.ofNat b.toNat :: chars bs with
      | '-' :: t => (true,t)
      | '+' :: t => (false,t)
      | _ => (false,Char.ofNat b.toNat :: chars bs)) = (false, Char.ofNat b.toNat :: chars bs) := by
      split
      · rename_i eq;exact False.elim (h₂ (List.cons.inj eq).1)
      · rename_i eq;exact False.elim (h₃ (List.cons.inj eq).1)
      · rfl
    let result (arg : Bool × List Char) : Spec.Action Value := do
      let some c := arg.2.head? | return .integer 0
      unless c.isDigit || c == '.' do return .integer 0
      let ([.numeric v], _, warning) := Spec.Tokenizer.decimal false arg.2 | return .integer 0
      if warning then
        Spec.Action.write "Overflow\r\n"
        Spec.Action.setColumn 0
      return if arg.1 then v.negate else v
    exact congrArg result step

end GWBasic.Proofs.Text.Expression.Builtin.Val
