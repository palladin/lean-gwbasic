import GWBasic.Proofs.Text.Expression.Symbols.Letters
import GWBasic.Proofs.Text.Expression.Steps
import GWBasic.Proofs.Text.Expression.Symbols.Name
import GWBasic.Proofs.Text.Expression.Calls.Clear
import GWBasic.Proofs.Text.Expression.Calls.Write
import GWBasic.Proofs.Text.Expression.Calls.Links
import GWBasic.Proofs.Text.Expression.Calls.Frame
import GWBasic.Proofs.Text.Expression.Indexed

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put compared compared_ge compared_eq get_compared read_put)
open Interactive.Entry.Flow (packed head size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Cursor)
open Spec (Code Datum)
open Temps (At)
open Control.Path (nextRegs)

variable {pc next : Int64} {s t : CPU.State} {m u : MachineState} {d e : MachineData}
  {gas n a i p last : Nat} {xs : Code} {c : Char} {cs : List Char} {b : UInt8} {letter : Fin 26}
  {v : Datum} {k : Success} {bs : List UInt8}

/-! A letter occupies one byte. Check the packed-literal tests before reading its successor. -/

verify_text L.skipToken .. L.readToken_8
verify_text L.nextLetter .. L.nextLetter_32

theorem skip (cur : Cursor last (b::bs) s) (word : letterByte b) :
    ∃ t, Frame s t nextRegs ∧ Cursor last bs t ∧
      Path 11 textpc%L.nextLetter s textpc%L.nextLetter_4 t := by
  let a := s.put .X30 (textpc%L.nextLetter_4).toUInt64.toBitVec
  have fa : Frame s a [.X30] := Frame.refl.put (by decide)
  have test : CPU.widen b ≠ 28 ∧ CPU.widen b ≠ 29 ∧ CPU.widen b ≠ 31 := by
    exact (by decide +kernel : ∀ b : UInt8, letterByte b → CPU.widen b ≠ 28 ∧
      CPU.widen b ≠ 29 ∧ CPU.widen b ≠ 31) b word
  have x : a.get .X1 = CPU.widen b := (fa.reg _ (by decide)).trans cur.head
  have q := steps% L.skipToken .. L.skipToken_8 from a
  rw [ite_eq_left (by simp [compared_eq,get_put,x];exact test.1)] at q
  have y := extendStep (extendStep q (textstep%L.skipTokenSingle _)) (textstep%L.skipTokenSingle_4 _)
  rw [ite_eq_left (by simp [compared_eq,get_compared,get_put,x];exact test.2.1)] at y
  have z := extendStep (extendStep y (textstep%L.skipTokenDouble _)) (textstep%L.skipTokenDouble_4 _)
  rw [ite_eq_left (by simp [compared_eq,get_compared,get_put,x];exact test.2.2)] at z
  have last' := extendStep (extendStep (extendStep z (textstep%L.readToken _))
    (textstep%L.readToken_4 _)) (textstep%L.readToken_8 _)
  have ptr := (Control.Reference.keep cur fa).next
  let z := compared (compared (compared (a.put .X4 (a.get .X4 + 1)) .X1 28) .X1 29) .X1 31
  let p := mask (a.get .X4 + 1)
  let t := (z.put .X27 p).put .X1 (CPU.widen (z.read p))
  have ft : Frame s t nextRegs := by unfold t z a;keep_registers
  refine ⟨t,ft,⟨ptr.fits,ptr.size,ptr.data.same rfl,?_,?_⟩,?_⟩
  · have := ptr.ptr
    simpa only [t,z,get_compared,Statement.fetchNext,get_put,ite_true,reduceCtorEq,ite_false] using this
  · have := ptr.head
    simpa only [t,p,z,Entry.read_compared,read_put,Statement.fetchNext,get_put,ite_true] using this
  simp only [CPU.returnPC,get_put,get_compared,read_put,ite_true,reduceCtorEq,ite_false] at last'
  have lr : a.get .X30 = (textpc%L.nextLetter_4).toUInt64.toBitVec := by unfold a;rw [get_put,ite_eq_left rfl]
  rw [lr] at last'
  exact (Path.step (textstep%L.nextLetter s)).add last'

/-! Iterate skipToken until the first nonidentifier byte and retain the exact packed cursor. -/

abbrev scanRegs : List XReg := .X0 :: nextRegs

theorem test (s : CPU.State) (byte : s.get .X1 = CPU.widen b) :
    ∃ t, Frame s t [.X0] ∧ Path 8 textpc%L.nextLetter_4 s
      (if letterByte b then textpc%L.nextLetter else textpc%L.nextLetter_36) t := by
  have a : ∀ b : UInt8,
      (¬ 26 ≤ CPU.widen b - 65 ↔ Defaults.alpha b) ∧
      (¬ 10 ≤ CPU.widen b - 48 ↔ 48 ≤ b.toNat ∧ b.toNat ≤ 57) ∧
      (CPU.widen b = 46 ↔ b = 46) := by decide +kernel
  obtain ⟨letter,digit,point⟩ := a b
  have p := steps% L.nextLetter_4 .. L.nextLetter_12 from s
  simp only [compared_ge,get_put,ite_true,byte,Bool.not_eq_true',decide_eq_false_iff_not,letter] at p
  by_cases alpha : Defaults.alpha b
  · rw [ite_eq_left alpha] at p
    rw [ite_eq_left (show letterByte b from .inl alpha)]
    exact ⟨_,(Frame.refl.put (by decide)).cmp,p.extend (by decide)⟩
  rw [ite_eq_right alpha] at p
  have q := extendStep (extendStep (extendStep p (textstep%L.nextLetter_16 _))
    (textstep%L.nextLetter_20 _)) (textstep%L.nextLetter_24 _)
  simp only [compared_ge,get_put,get_compared,ite_true,reduceCtorEq,ite_false,byte,
    Bool.not_eq_true',decide_eq_false_iff_not,digit] at q
  by_cases dig : 48 ≤ b.toNat ∧ b.toNat ≤ 57
  · rw [ite_eq_left dig] at q
    rw [ite_eq_left (show letterByte b from .inr (.inl dig))]
    exact ⟨_,((Frame.refl.put (by decide)).cmp.put (by decide)).cmp,q.extend (by decide)⟩
  rw [ite_eq_right dig] at q
  have z := extendStep (extendStep q (textstep%L.nextLetter_28 _)) (textstep%L.nextLetter_32 _)
  simp only [compared_eq,get_put,get_compared,reduceCtorEq,ite_false,byte,beq_iff_eq,point] at z
  simp only [letterByte,alpha,dig,false_or]
  exact ⟨_,((Frame.refl.put (by decide)).cmp.put (by decide)).cmp.cmp,z⟩

theorem loop (ok : ∀ d ∈ c::cs, letterByte d.toNat.toUInt8)
    (endByte : ¬letterByte (head xs)) (cur : Cursor last (packed (text (c::cs) xs)) s) :
    ∃ t, Frame s t scanRegs ∧ Cursor last (packed xs) t ∧
      Path (19*(cs.length+1)) textpc%L.nextLetter s textpc%L.nextLetter_36 t := by
  induction cs generalizing s c
  all_goals
    obtain ⟨a,fa,ptr,pa⟩ := skip cur (ok c (by simp))
    obtain ⟨d,fd,pd⟩ := test a ptr.head
    have fr : Frame s d scanRegs := (fa.weaken (by decide)).trans (fd.weaken (by decide))
    have step := pa.add pd
    have cursor := Control.Reference.keep ptr fd
  case nil =>
    change Path 19 _ _ (if letterByte (head xs) then textpc%L.nextLetter else textpc%L.nextLetter_36) d at step
    rw [ite_eq_right endByte] at step
    exact ⟨d,fr,cursor,step⟩
  case cons b bs ih =>
    change Path 19 _ _ (if letterByte b.toNat.toUInt8 then textpc%L.nextLetter else textpc%L.nextLetter_36) d at step
    rw [ite_eq_left (ok b (by simp))] at step
    obtain ⟨t,ft,cur',pt⟩ := ih (s:=d) (c:=b) (fun x mem => ok x (by simp [mem])) cursor
    exact ⟨t,fr.trans ft,cur',(step.add pt).extend (by rw [List.length_cons];omega)⟩

/-! The name lookup routine saves its caller, input pointer and mode. Both index slots start at zero. -/

section
open Calls (Space Slot)

structure Saved (d : MachineData) (p : Nat) (s : CPU.State) : Prop where
  outer : Slot d p (s.get .X28)
  back : Slot d (p+8) (s.get .X30)
  two : Slot d (p+16) (s.get .X2)
  stack : Slot d (p+24) (s.get .X6)
  start : Slot d (p+32) (s.get .X4)
  mode : Slot d (p+40) (s.get .X3)
  first : Slot d (p+64) 0
  second : Slot d (p+72) 0

theorem Saved.keep (h : Saved d p s) (sp : Space d p) (hi : p+96 ≤ 262144)
    (k : CPU.PreservesUpper d e) : Saved e p s := by
  have := sp.lower
  exact ⟨h.outer.keep (by omega) k,h.back.keep (by omega) k,h.two.keep (by omega) k,
    h.stack.keep (by omega) k,h.start.keep (by omega) k,h.mode.keep (by omega) k,
    h.first.keep (by omega) k,h.second.keep (by omega) k⟩

theorem save (h : At n textpc%L.lookup s m) (sp : Space m.data (p+96))
    (lo : 196608 ≤ p) (gas : Nat) :
    ∃ b, At n textpc%L.lookup_20 s b ∧ Space b.data p ∧
      Calls.Preserved (p+96) m.data b.data ∧ Saved b.data p s ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  have hi := sp.upper
  have sub := Calls.sub (off := 96) sp (by omega) textpc%L.lookup
  rw [Nat.add_sub_cancel] at sub
  obtain ⟨b,hb,sb,kb,_,eb⟩ := Calls.adjust (cap := p+96) h sp lo (by omega)
    (by have := sp.aligned;omega) sub (gas+4)
  obtain ⟨d,hd,sd,kd,d28,d30,_,ed⟩ := Calls.store hb sb .X28 .X30 0 (by omega) hi (gas+3)
  obtain ⟨a,ha,sa,ka,a2,a6,keepA,ea⟩ := Calls.store hd sd .X2 .X6 16 (by omega) hi (gas+2)
  obtain ⟨v,hv,sv,kv,v4,v3,keepV,ev⟩ := Calls.store ha sa .X4 .X3 32 (by omega) hi (gas+1)
  obtain ⟨u,hu,su,ku,u1,u2,keepU,eu⟩ := Calls.clearPair hv sv 64 (by omega) hi gas
  refine ⟨u,hu,su,(((kb.trans kd).trans ka).trans kv).trans ku,?_,
    eb.trans (ed.trans (ea.trans (ev.trans eu)))⟩
  refine ⟨?_,?_,?_,?_,?_,?_,u1,u2⟩
  · exact keepU _ _ (by omega) (by omega) (keepV _ _ (by omega) (by omega) (keepA _ _ (by omega) (by omega) d28))
  · exact keepU _ _ (by omega) (by omega) (keepV _ _ (by omega) (by omega) (keepA _ _ (by omega) (by omega) d30))
  · exact keepU _ _ (by omega) (by omega) (keepV _ _ (by omega) (by omega) a2)
  · exact keepU _ _ (by omega) (by omega) (keepV _ _ (by omega) (by omega) a6)
  · exact keepU _ _ (by omega) (by omega) v4
  · exact keepU _ _ (by omega) (by omega) v3

end

/-! Load a byte from the default type table or one of the two names being compared. -/

open ImageIndex (opcode codeSize)

theorem lowLoad {base off reg : XReg} (h : At n pc s m)
    (addr : s.get base + s.get off = .ofNat 64 i) (fit : i < 65536) (value : s.read (.ofNat 64 i) = b)
    (gas : Nat) (ins : opcode pc = ⟨.W32,.LDRB reg (Temps.indexed base off)⟩ := by rfl)
    (ok : AArch64.ordinary reg := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.put reg (CPU.widen b)) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have data : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have mapped := data.mem (.ofNat 64 i) (by rw [BitVec.toNat_ofNat];omega)
  rw [CPU.State.read,small_mask fit] at value
  rw [value] at mapped
  have run := Temps.loadIndexed (pc := pc) data reg base off addr mapped
  rw [←ins] at run
  exact h.assign run gas ok bound valid (by rw [ins];exact nofun)

end GWBasic.Proofs.Text.Expression.Symbols
