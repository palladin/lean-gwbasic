import GWBasic.Proofs.Text.Expression.Binary.Apply

namespace GWBasic.Proofs.Text.Expression.Binary.Strings

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Control.Path renaming more → silent
open Temps (At)
open Spec (Datum Code)
open Spec.Expression (Infix)
open High (HasByte)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas : Nat} {p : Word} {b : UInt8} {x y : String} {op : Infix} {w shadow : Spec.Workspace}
  {env : Runtime} {loc : Option Nat} {lines : List Spec.Line} {last : Nat} {st : Stack}
  {r : Statement.Fragment} {xs : Code} {k : Action.Done Datum}

/-! The operands use separate slots. Compute both addresses without changing the saved indices. -/

verify_text L.stringLeft_12 .. L.stringLeft_16

theorem base (h : d.regs.X26 = 65536) :
    Machine.cpu ImageIndex.code.labels ⟨d,textpc%L.stringLeft_8⟩ (opcode textpc%L.stringLeft_8) =
      .ok ⟨CPU.assign d .X0 73728,textpc%L.stringLeft_12⟩ := by
  change @Except.ok String MachineState
    ⟨CPU.assign d .X0 (d.regs.X26.toBitVec.take 64 + 8192),textpc%L.stringLeft_12⟩ = _
  rw [h]
  rfl

theorem addresses (h : At n textpc%L.stringLeft_8 s m) (gas : Nat) :
    ∃ t u, Frame s t [.X0,.X19,.X20] ∧ At n textpc%L.stringLeft_20 t u ∧
      t.get .X19 = address (s.get .X17) ∧ t.get .X20 = address (s.get .X16) ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨b,hb,kb,x⟩ := h.assign (base h.area.base) (gas+2)
  let a := s.put .X0 73728
  let c := a.put .X19 (a.get .X0 + (a.get .X17 <<< 8))
  let t := c.put .X20 (c.get .X0 + (c.get .X16 <<< 8))
  have run := (silent (gas := 1) (textstep%L.stringLeft_12 a)).trans
    (silent (gas := 0) (textstep%L.stringLeft_16 c))
  obtain ⟨u,last,k,y⟩ := hb.path run gas
  refine ⟨t,u,?_,last,?_,?_,kb.trans k,x.trans y⟩
  · unfold t c a;keep_registers
  all_goals simp [t,c,a,address,get_put]

theorem load {r base : XReg} (h : At n pc s m) (addr : s.get base = p)
    (byte : HasByte m.data p b) (gas : Nat)
    (ins : opcode pc = ⟨.W32,.LDRB r (Block.atReg base)⟩ := by rfl)
    (ok : AArch64.ordinary r := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.put r (CPU.widen b)) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have pos : CPU.val m.data base = p := (h.rep.state.data.vars base).trans addr
  apply h.assign _ gas ok bound valid (by rw [ins];exact nofun)
  rw [ins]
  apply Block.byteLoad
  rw [pos];exact byte

/-! Both length bytes are loaded from distinct temporaries. The saved left slot can hold the output. -/

structure Pair (a n : Nat) (s : CPU.State) (d : MachineData) (x y : String) : Prop where
  left : StringAt d (s.get .X17) x
  right : StringAt d (s.get .X16) y
  first : a ≤ (s.get .X17).toNat
  apart : (s.get .X17).toNat < (s.get .X16).toNat
  last : (s.get .X16).toNat < n
  tag : s.get .X15 = 1
  dest : s.get .X19 = address (s.get .X17)
  src : s.get .X20 = address (s.get .X16)
  len : s.get .X21 = .ofNat 64 x.length
  size : s.get .X22 = .ofNat 64 y.length

theorem Pair.keep {rs : List XReg} (h : Pair a n s d x y) (fr : Frame s t rs)
    (upper : CPU.PreservesUpper d e)
    (same : ∀ r ∈ [XReg.X17,.X16,.X15,.X19,.X20,.X21,.X22], r ∉ rs := by decide) :
    Pair a n t e x y := by
  constructor <;> simp only [fr.reg .X17 (same _ (by decide)),fr.reg .X16 (same _ (by decide)),
    fr.reg .X15 (same _ (by decide)),fr.reg .X19 (same _ (by decide)),fr.reg .X20 (same _ (by decide)),
    fr.reg .X21 (same _ (by decide)),fr.reg .X22 (same _ (by decide))]
  exact h.left.keep upper
  exact h.right.keep upper
  exact h.first
  exact h.apart
  exact h.last
  exact h.tag
  exact h.dest
  exact h.src
  exact h.len
  exact h.size

theorem fromByte (small : i < 256) : CPU.widen i.toUInt8 = .ofNat 64 i := by
  rw [Interactive.Entry.Packed.widen_nat]
  simp [Nat.toUInt8,Nat.mod_eq_of_lt small]

theorem lengths (h : Top w env shadow r loc lines last dst st n xs textpc%L.stringLeft_8 s m)
    (lhs : ValueAt st.floor a s m.data (.str x)) (rhs : Right a n s m.data (.str y))
    (tag : s.get .X8 = CPU.widen (byte op)) (gas : Nat) :
    ∃ t u, Top w env shadow r loc lines last dst st n xs textpc%L.stringLeft_28 t u ∧
      Pair st.floor n t u.data x y ∧ t.get .X8 = CPU.widen (byte op) ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  cases lhs.result with
  | str one l =>
    cases rhs with
    | str _ rr limits =>
      obtain ⟨c,b,fc,hb,dest,src,kb,first⟩ := addresses h.machine (gas+2)
      obtain ⟨f,hf,kf,second⟩ := load (r := .X21) hb dest (l.keep kb).length (gas+1)
      let j := c.put .X21 (CPU.widen x.length.toUInt8)
      have ptr : j.get .X20 = address (s.get .X16) := by simp [j,get_put,src]
      obtain ⟨u,last,ku,third⟩ := load (r := .X22) hf ptr (rr.keep (kb.trans kf)).length gas
      let t := j.put .X22 (CPU.widen y.length.toUInt8)
      have fr : Frame s t [.X0,.X19,.X20,.X21,.X22] :=
        ((fc.weaken (by decide)).put (by decide)).put (by decide)
      have kept := kb.trans (kf.trans ku)
      refine ⟨t,u,h.move fr last kept,?_,(fr.reg _ (by decide)).trans tag,(first.trans second).trans third⟩
      have lo := lhs.slot x rfl
      constructor
      · rw [fr.reg _ (by decide)];exact l.keep kept
      · rw [fr.reg _ (by decide)];exact rr.keep kept
      · rw [fr.reg _ (by decide)];exact lo.1
      · rw [fr.reg _ (by decide),fr.reg _ (by decide)];omega
      · rw [fr.reg _ (by decide)];exact limits.2
      · exact (fr.reg _ (by decide)).trans one
      · rw [fr.reg .X17 (by decide)];simp [t,j,get_put,dest]
      · rw [fr.reg .X16 (by decide)];simp [t,j,get_put,src]
      · simp [t,j,get_put,fromByte l.short]
      · simp [t,get_put,fromByte rr.short]

end GWBasic.Proofs.Text.Expression.Binary.Strings
