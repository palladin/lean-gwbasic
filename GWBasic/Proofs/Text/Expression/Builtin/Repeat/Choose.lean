import GWBasic.Proofs.Text.Expression.Builtin.Repeat.Fill
import GWBasic.Proofs.Text.Expression.Calls.Remember
import GWBasic.Proofs.Text.Expression.Builtin.FirstByte
import GWBasic.Proofs.Text.Expression.Builtin.Address

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineData MachineState)
open Statement (Fragment)
open Control (Correction)
open Spec (Code Datum)
open Interactive.Entry.Packed (Holds)
open Interactive.Entry.Flow (size)
open Temps (At Kept)
open Spec.Session (perform)
open Control.Reference (keep)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs : Code} {P : Invariant} {last : Nat} {a n : Nat} {v : Datum}
  {pending : Spec.Pending} {k : Success} {st : Stack} {b : UInt8}

namespace Builtin

open Calls (Slot)

variable {next : Int64} {tail : Code} {f : Fn} {c : Context st dst f} {target : Int64}
  {done : Action.Done Datum} {x : String} {i : Word}

namespace Repeat

open Temps (ptr start plus)

variable {j count : Nat} {ch : Char} {e : MachineData}

/-! All iterations of the descending byte copy, including the zero-count exit. -/

verify_text L.repeatByte_8 .. L.repeatByte_12

theorem store (h : At (n+1) textpc%L.repeatByte_4 s m)
    (pos : s.get .X16 = ptr n) (byte : CPU.byte (s.get .X19) = ch.toNat.toUInt8)
    (fill : Fill m.data n count (j+1) ch) (idx : s.get .X20 = .ofNat 64 (j+1)) (gas : Nat) :
    ∃ u, At (n+1) textpc%L.repeatByte_8 s u ∧ Fill u.data n count j ch ∧
      Kept n m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let addr := ptr n + BitVec.ofNat 64 (j+1)
  have := fill.small
  have := fill.short
  have := fill.remaining
  have p : addr.toNat = Temps.start n + (j+1) := plus fill.small (by omega)
  have hi : addr.toNat < 139264 := by rw [p,Temps.start];omega
  have mapped := h.area.mapped addr (by rw [p,Temps.start];omega) hi
  have loc : s.get .X16 + s.get .X20 = addr := by rw [pos,idx]
  have act := Temps.storeIndexed (pc := textpc%L.repeatByte_4) (h.rep.state.data.pc s.pc)
    .X19 .X16 .X20 loc byte mapped
  obtain ⟨after,k,eq⟩ := h.save (by omega : Temps.start n ≤ addr.toNat) hi act gas
  exact ⟨_,after,fill.put,k,eq⟩

theorem loop (h : At (n+1) textpc%L.repeatByte s m)
    (pos : s.get .X16 = ptr n) (byte : CPU.byte (s.get .X19) = ch.toNat.toUInt8)
    (fill : Fill m.data n count j ch) (idx : s.get .X20 = .ofNat 64 j) (gas : Nat) :
    ∃ t u, Frame s t [.X20] ∧ At (n+1) textpc%L.functionDone t u ∧
      Fill u.data n count 0 ch ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+4*j+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  induction j generalizing s m with
  | zero =>
    obtain ⟨u,last',k,eq⟩ := h.branch false .X20 "functionDone" textpc%L.functionDone gas
    rw [idx,ite_eq_left (by decide)] at last'
    exact ⟨s,u,.refl,last',fill.keep k,.upper k,eq⟩
  | succ j ih =>
    have := fill.remaining
    have := fill.short
    have nz : ¬Control.ZeroBranch.take false (s.get .X20) = true := by
      rw [idx,Control.ZeroBranch.take,ite_eq_right (by decide),beq_iff_eq]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat] at this;change _ = 0 at this;omega
    let g := gas+4*j+1
    obtain ⟨a,h₁,k₁,x₁⟩ := h.branch false .X20 "functionDone" textpc%L.functionDone (g+3)
    rw [ite_eq_right nz] at h₁
    obtain ⟨b,h₂,tail,k₂,x₂⟩ := store h₁ pos byte (fill.keep k₁) idx (g+2)
    let q := s.put .X20 (s.get .X20 - 1)
    have fr : Frame s q [.X20] := Frame.refl.put (by decide)
    have next : q.get .X20 = .ofNat 64 j := by
      unfold q
      rw [get_put,ite_eq_left rfl,idx,BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    obtain ⟨d,h₃,k₃,x₃⟩ := h₂.step (textstep%L.repeatByte_8 s) (g+1)
    obtain ⟨e,h₄,k₄,x₄⟩ := h₃.step (textstep%L.repeatByte_12 q) g
    obtain ⟨t,u,fr',last',value,k₅,x₅⟩ := ih h₄ ((fr.reg _ (by decide)).trans pos)
      (by rw [fr.reg _ (by decide),byte]) (tail.keep (k₃.trans k₄)) next
    rw [show gas + 4*(j+1)+1 = g+4 by unfold g;omega]
    exact ⟨t,u,fr.trans fr',last',value,
      (((Kept.upper k₁).trans k₂).trans (.upper (k₃.trans k₄))).trans k₅,
      x₁.trans (x₂.trans (x₃.trans (x₄.trans x₅)))⟩

/-! Load the count after allocation and package the filled slot as a value. -/

verify_text L.fillText .. L.fillText

abbrev withCount (c : Context st dst .string) (count : Nat) :=
  Calls.localWord c.stack 40 (.ofNat 64 count)

theorem write {c : Context st dst .string}
    (h : Top w env shadow r loc lines last target (withCount c count) n xs textpc%L.fillText s m)
    (len : count ≤ 255) (byte : ch.toNat ≤ 255) (reg : CPU.byte (s.get .X19) = ch.toNat.toUInt8)
    (gas : Nat) :
    ∃ t u, Waiting w env shadow r loc lines last c (n+1) xs textpc%L.functionDone t u ∧
      ValueAt st.floor (n+1) t u.data (.str (String.ofList (List.replicate count ch))) ∧
      Console.cycle .terminal (gas+4*count+14) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have small : n < 256 := by have := h.capacity;omega
  let g := gas+4*count+1
  obtain ⟨q,a,fa,ha,idx,pos,tag,_,ka,xa⟩ :=
    Temps.call h.machine small (dst := textpc%L.fillText_4) (textstep%L.fillText s) (g+2)
  have before := (Calls.retrieve h).2
  have wait := Waiting.ofTop before fa ha ka (by omega) (by omega)
  have countAt : Slot a.data (c.p+40) (.ofNat 64 count) :=
    ((h.stack.native.keep ka).saved (c.p+40) (.ofNat 64 count) List.mem_cons_self).2.2
  obtain ⟨b,hb,kb,xb⟩ := Calls.one ha wait.space .X20 40 countAt (g+1)
  let d := q.put .X20 (.ofNat 64 count)
  have fb : Frame q d [.X20] := Frame.refl.put (by decide)
  have size : d.get .X20 = .ofNat 64 count := by simp [d,get_put]
  have low : CPU.byte (d.get .X20) = count.toUInt8 := by
    rw [size,←widen _ (by omega)]
    exact (by decide +kernel : ∀ b : UInt8, CPU.byte (CPU.widen b) = b) _
  have addr := (fb.reg _ (by decide)).trans pos
  obtain ⟨e,he,length,ke,_,xe⟩ := hb.field small (j := 0) (by decide) addr .X20 low g
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at length
  have fill : Fill e.data n count count ch := ⟨small,by omega,Nat.le_refl _,length,fun _ _ _ => by omega⟩
  have data : CPU.byte (d.get .X19) = ch.toNat.toUInt8 := by
    rw [fb.reg _ (by decide),fa.reg _ (by decide),reg]
  obtain ⟨t,u,ft,last',result,kt,xt⟩ := loop he addr data fill size gas
  have all : Frame s t (.X20 :: Temps.allocated) :=
    (fa.weaken (by decide)).trans ((fb.trans ft).weaken (by decide))
  have slot := (Literal.Slot.keep (Literal.Slot.mk tag idx pos) (fb.trans ft))
  have returned : Returned t u.data (.str (String.ofList (List.replicate count ch))) := by
    apply Returned.str slot.tag
    rw [slot.idx]
    exact result.result byte
  refine ⟨t,u,Waiting.ofTop before all last' (((ka.trans (.upper kb)).trans ke).trans kt)
    (by omega) (by omega),⟨returned,?_⟩,xa.trans (xb.trans (xe.trans xt))⟩
  intro _ _
  have : st.floor ≤ n := before.stack.floor
  rw [slot.idx,BitVec.toNat_ofNat];omega

/-! STRING$ accepts a numeric byte or the first character of a nonempty string. -/

section
open Spec.Expression (repeatCharacter)

variable {c : Context st dst .string}

verify_text L.repeatString_24 .. L.repeatString_40
verify_text L.repeatFirst .. L.repeatFirst

theorem numeric {z : Spec.Value} (h : Top w env shadow r loc lines last target (withCount c count)
    n xs textpc%L.repeatString_32 s m)
    (held : Holds s z) (len : count ≤ 255) (repair : Correction P)
    (enough : budget st xs + 381 ≤ gas) (cont : Result P w shadow r loc lines last c xs pending done) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (repeatCharacter count (.num z)) done) (Console.cycle .terminal gas (.running none m)) := by
  simp only [repeatCharacter]
  rw [Action.bind]
  apply Coercion.byteCall repair pending _ h (.num held) (next := textpc%L.repeatString_36)
    (textstep%L.repeatString_32 s) enough (by unfold budget;omega)
  intro t u i g top value small le
  have room := le
  unfold budget at room
  obtain ⟨j,rfl⟩ := splitGas g (4*count+16)
  let q := t.put .X19 (t.get .X17)
  have fr : Frame t q [.X19] := Frame.refl.put (by decide)
  obtain ⟨a,ha,ka,xa⟩ := top.machine.step (textstep%L.repeatString_36 t) (j+4*count+15)
  obtain ⟨b,hb,kb,xb⟩ := ha.step (textstep%L.repeatString_40 q) (j+4*count+14)
  have code : (Char.ofNat i).toNat = i := by
    have := Entry.Reader.char_code i.toUInt8
    rwa [show i.toUInt8.toNat = i from Nat.mod_eq_of_lt (by omega)] at this
  have reg : CPU.byte (q.get .X19) = (Char.ofNat i).toNat.toUInt8 := by
    unfold q
    rw [get_put,ite_eq_left rfl,value,code,←widen _ (by omega)]
    exact (by decide +kernel : ∀ b : UInt8, CPU.byte (CPU.widen b) = b) _
  obtain ⟨y,e,wait,val,run⟩ := write (top.move fr hb (ka.trans kb)) len (by omega : (Char.ofNat i).toNat ≤ 255) reg j
  rw [←Nat.add_assoc,xa,xb,run]
  exact cont wait val (by omega)

theorem text (h : Top w env shadow r loc lines last target (withCount c count) n xs textpc%L.repeatFirst s m)
    (tag : s.get .X15 = 1) (slot : StringAt m.data (s.get .X17) x) (len : count ≤ 255)
    (repair : Correction P) (enough : budget st xs ≤ gas)
    (cont : Result P w shadow r loc lines last c xs pending done) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (repeatCharacter count (.str x)) done) (Console.cycle .terminal gas (.running none m)) := by
  have room := enough
  unfold budget at room
  obtain ⟨j,rfl⟩ := splitGas gas (4*count+23)
  obtain ⟨q,a,ha,ptr,slot',xa⟩ := addressOf h (next := textpc%L.repeatFirst_4)
    (textstep%L.repeatFirst s) tag slot (j+4*count+17)
  obtain ⟨t,b,fr,hb,string,xb⟩ := nonempty ha slot' ptr (j+4*count+15)
  rw [←Nat.add_assoc,xa,xb,repeatCharacter]
  cases chars : x.toList with
  | nil =>
    rw [chars,ite_eq_left rfl] at hb
    exact hb.active.fail repair .illegal pending (by omega)
  | cons ch cs =>
    rw [chars,ite_eq_right (by simp)] at hb
    obtain ⟨d,hd,kd,xd⟩ := firstByte hb string ((fr.reg _ (by decide)).trans ptr) .X19 chars (j+4*count+14)
    let v := t.put .X19 (CPU.widen ch.toNat.toUInt8)
    have fd : Frame t v [.X19] := Frame.refl.put (by decide)
    have reg : CPU.byte (v.get .X19) = ch.toNat.toUInt8 := by
      unfold v
      rw [get_put,ite_eq_left rfl]
      exact (by decide +kernel : ∀ b : UInt8, CPU.byte (CPU.widen b) = b) _
    have bound := slot.bytes ch (by simp [chars])
    obtain ⟨y,e,wait,val,run⟩ := write (hb.move fd hd kd) len bound reg j
    rw [xd,run]
    exact cont wait val (by omega)

end

/-! The runtime tag determines whether the second argument is converted or read as a byte string. -/

open Spec.Expression (repeatCharacter)

variable {c : Context st dst .string}

theorem second (h : Top w env shadow r loc lines last target (withCount c count)
    n xs textpc%L.repeatString_24 s m)
    (val : ValueAt st.floor n s m.data v) (len : count ≤ 255)
    (repair : Correction P) (enough : budget st xs + 383 ≤ gas)
    (cont : Result P w shadow r loc lines last c xs pending done) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (repeatCharacter count v) done) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  let t := Entry.compared s .X15 1
  have fr : Frame s t [] := Frame.refl.cmp
  obtain ⟨a,ha,ka,xa⟩ := h.machine.step (textstep%L.repeatString_24 s) (j+1)
  obtain ⟨b,hb,kb,xb⟩ := ha.step (textstep%L.repeatString_28 t) j
  have top := h.move fr hb (ka.trans kb)
  have test : t.equal = true ↔ t.get .X15 = 1 := by
    rw [fr.reg _ (by decide)]
    unfold t
    rw [Entry.compared_eq,beq_iff_eq]
  rw [xa,xb]
  cases (val.keep fr (ka.trans kb)).result with
  | num held =>
    have bad : t.get .X15 ≠ 1 := by
      rw [held.width_eq]
      cases Spec.Value.kind _ <;> decide
    rw [ite_eq_right (mt test.mp bad)] at top
    exact numeric top held len repair (by omega) cont
  | str tag slot =>
    rw [ite_eq_left (test.mpr tag)] at top
    exact text top tag slot len repair (by omega) cont

theorem free (c : Context st dst f) (off : Nat) (lo : 40 ≤ off) (hi : off+8 ≤ 80) :
    Calls.Free c.stack off := by
  intro i val mem
  change i+8 ≤ c.p + off ∨ c.p + off + 8 ≤ i
  rcases List.mem_append.mp mem with now|prev
  · simp only [Context.slots,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at now
    rcases now with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  · have := c.older i val prev
    have := c.offset
    omega

end Repeat
end Builtin
end GWBasic.Proofs.Text.Expression
