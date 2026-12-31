import GWBasic.Proofs.Text.Terminal.Slots
import GWBasic.Proofs.Text.Expression.Path

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Control (Active)
open Interactive.Entry (Frame get_put)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Datum)
open Statement (Fragment)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {pc : Int64} {loc : Option Nat} {lines : List Spec.Line}
  {gas n i j a last : Nat} {b : UInt8} {xs : Code} {r : Fragment} {reg : XReg}

/-! At command entry the tag is saved and all three argument slots are reset to 256. -/

section
variable {off : Nat} {key : Setting}

verify_text L.screenCommand_4 .. L.screenCommand_4
verify_text L.screenCommand_20 .. L.screenField_44
verify_text L.screenField_52 .. L.screenEmpty_4
verify_text L.screenEmpty_12 .. L.screenApply_24
verify_text L.screenApply_32 .. L.screenApply_40
verify_text L.screenReady_16 .. L.widthCommand_12
verify_text L.widthValid_4 .. L.widthValid_8

def emptySlots (d : MachineData) := put (put (put d 0 256) 1 256) 2 256

theorem reset (tag : HasWord d 65992 key.tag) : Slots (emptySlots d) key [] := by
  refine ⟨tagKept (by decide) _ (tagKept (by decide) _ (tagKept (by decide) _ tag)),?_,?_⟩
  · intro i j
    simp [field]
  intro i lt
  have cases' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases' with rfl|rfl|rfl
  · exact other _ (by decide) (by decide) (by decide) _
      (other _ (by decide) (by decide) (by decide) _ (stored d 0 none))
  · exact other _ (by decide) (by decide) (by decide) _ (stored _ 1 none)
  · exact stored _ 2 none

theorem sentinel (h : Active w env shadow loc lines pc s m) (value : s.get .X0 = 256)
    (i gas : Nat) (lt : i < 3 := by decide)
    (ins : opcode pc = ⟨.W32,.STRH XReg.X0 (atOffset (slot i))⟩ := by rfl)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    let u : MachineState := ⟨put m.data i 256,pc+4⟩
    Active w env shadow loc lines (pc+4) s u ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have data := h.here.rep.state.data.pc s.pc
  have buf := changed i 256 lt
  have step := rawHalf (pc:=pc) (off:=slot i) (i:=256) h.here.base (by unfold slot;omega)
    ((congrFun data.values .X0).trans value) (by decide) (mapped h.saved.persistent buf.low buf.high)
  rw [←ins] at step
  exact write h buf step gas bound valid (by rw [ins];exact nofun)

theorem initial (h : Active w env shadow loc lines textpc%L.screenCommand s m)
    (tag : s.get .X1 = .ofNat 64 key.tag) (scratch : Count m.data 0) (gas : Nat) :
    ∃ t u, Frame s t [.X0] ∧ Active w env shadow loc lines textpc%L.screenCommand_20 t u ∧
      Count u.data 0 ∧ Slots u.data key [] ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨start,a⟩ := saveWord h .X1 456 tag (gas+4)
  have fr : Frame s (s.put .X0 256) [.X0] := Frame.refl.put (by decide)
  obtain ⟨t,next,high,b⟩ := start.advance fr (textstep%L.screenCommand_4 _) (gas+3)
  have value : (s.put .X0 256).get .X0 = 256 := by simp [get_put]
  obtain ⟨first,c⟩ := sentinel next value 0 (gas+2)
  obtain ⟨second,d⟩ := sentinel first value 1 (gas+1)
  obtain ⟨third,e⟩ := sentinel second value 2 gas
  have kept : HasWord t.data 65992 key.tag :=
    (high.memory _ _ (by decide) (by decide)).trans (High.read _ _ _)
  have zero : Count t.data 0 :=
    (high.memory _ _ (by decide) (by decide)).trans
      ((High.other _ _ _ (by decide) (by decide) (by decide)).trans scratch)
  refine ⟨_,_,fr,third,?_,reset kept,a.trans (b.trans (c.trans (d.trans e)))⟩
  exact ((changed 2 256 (by decide)).same _ _ _ (by decide) (by decide)).trans
    (((changed 1 256 (by decide)).same _ _ _ (by decide) (by decide)).trans
      (((changed 0 256 (by decide)).same _ _ _ (by decide) (by decide)).trans zero))

end

/-! A computed byte replaces its own sentinel and leaves both adjacent arguments and the saved command intact. -/

section
open Evaluation (Focus)

variable {off : Nat} {vs : Args} {key : Setting}

theorem record (h : Focus w env shadow r loc lines last n xs textpc%L.screenField_48 s m)
    (buf : Slots m.data key vs) (fit : vs.length < 3)
    (ptr : s.get .X2 = .ofNat 64 (slot vs.length))
    (value : s.get .X17 = .ofNat 64 i) (limit : i ≤ 255) (gas : Nat) :
    ∃ u, Focus w env shadow r loc lines last n xs textpc%L.screenField_52 s u ∧
      Slots u.data key (vs++[some i]) ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have data := h.active.here.rep.state.data.pc s.pc
  have patch := changed vs.length i fit
  have step := indexed h.active.here.base ((congrFun data.values .X2).trans ptr)
    ((congrFun data.values .X17).trans value) limit (mapped h.active.saved.persistent patch.low patch.high)
  obtain ⟨after,run⟩ := write h.active patch step gas
  exact ⟨_,⟨h.ok,h.input,h.source,after,h.cursor,
    (patch.same _ _ _ (by decide) (by decide)).trans h.counter,h.capacity⟩,
    buf.append fit limit,run⟩

theorem fetch (h : Active w env shadow loc lines pc s m) (buf : Slots m.data key vs)
    (reg : XReg) (i gas : Nat) (lt : i < 3 := by decide)
    (op : opcode pc = ⟨.W32,.LDRH reg (atOffset (slot i))⟩ := by rfl)
    (ok : AArch64.ordinary reg := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel)
    (scratch : reg ∉ [XReg.X9,.X11,.X24,.X12,.X10,.X13] := by decide) :
    ∃ b, Active w env shadow loc lines (pc+4) (s.put reg (.ofNat 64 (code (field vs i)))) b ∧
      Slots b.data key vs ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  have step := load (pc:=pc) (off:=slot i) h.here.base (by unfold slot;omega) reg (buf.small i).le (buf.read i lt)
  rw [←op] at step
  obtain ⟨b,next,kept,run⟩ := h.assigned step gas ok bound valid (by rw [op];exact nofun) scratch
  exact ⟨b,next,buf.keep (.upper kept),run⟩

def target : Setting → Int64
  | .screen => textpc%L.screenReady_40
  | .color => textpc%L.colorCommand
  | .width => textpc%L.widthCommand
  | .locate => textpc%L.locateCommand

structure Loaded (s : CPU.State) (vs : Args) : Prop where
  small : ∀ i, Small (field vs i)
  first : s.get .X3 = .ofNat 64 (code (field vs 0))
  second : s.get .X5 = .ofNat 64 (code (field vs 1))
  third : s.get .X7 = .ofNat 64 (code (field vs 2))

end

/-! Read the three arguments and dispatch on the saved command byte. -/

open Control.Path (exec more reach)
open Interactive.Entry.Test (Case Checks)

variable {vs : Args} {key : Setting} {v : Datum}

private def commands : List Case :=
  [⟨.eq,154,textpc%L.colorCommand⟩,⟨.eq,156,textpc%L.locateCommand⟩,⟨.eq,155,textpc%L.widthCommand⟩]

private theorem checks : Checks exec .X2 textpc%L.screenReady_40 textpc%L.screenReady_16 commands := by
  text_chain L.screenReady_16 to L.screenReady_40

theorem ready (h : Active w env shadow loc lines textpc%L.screenReady s m)
    (buf : Slots m.data key vs) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Active w env shadow loc lines (target key) t u ∧
      Loaded t vs ∧ Frame s t [.X2,.X3,.X5,.X7] ∧
      Console.cycle .terminal (gas+10) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,ha,ka,sa⟩ := loadWord h .X2 456 buf.command (gas+9)
  obtain ⟨b,hb,kb,sb⟩ := fetch ha (buf.keep (.upper ka)) .X3 0 (gas+8)
  obtain ⟨c,hc,kc,sc⟩ := fetch hb kb .X5 1 (gas+7)
  obtain ⟨d,hd,_,sd⟩ := fetch hc kc .X7 2 (gas+6)
  let v := (((s.put .X2 (.ofNat 64 key.tag)).put .X3 (.ofNat 64 (code (field vs 0)))).put
    .X5 (.ofNat 64 (code (field vs 1)))).put .X7 (.ofNat 64 (code (field vs 2)))
  have fr : Frame s v [.X2,.X3,.X5,.X7] := by unfold v; keep_registers
  obtain ⟨t,ft,k,le,path⟩ := Expression.Path.test checks v
  have select : Interactive.Entry.Test.select textpc%L.screenReady_40 (v.get .X2) commands = target key := by
    simp only [v,get_put,reduceCtorEq,↓reduceIte]
    cases key <;> rfl
  rw [select] at path
  change k ≤ 6 at le
  have step := path 0
  rw [Nat.zero_add] at step
  obtain ⟨u,last,run⟩ := reach hd ft step (gas+6-k)
  rw [Nat.sub_add_cancel (by omega)] at run
  refine ⟨gas+6-k,t,u,by omega,last,⟨buf.small,?_,?_,?_⟩,fr.trans (ft.weaken (by simp)),?_⟩
  · rw [ft.reg _ (by decide)];simp [v,get_put]
  · rw [ft.reg _ (by decide)];simp [v,get_put]
  · rw [ft.reg _ (by decide)];simp [v,get_put]
  · exact sa.trans (sb.trans (sc.trans (sd.trans run)))

end GWBasic.Proofs.Text.Terminal
