import GWBasic.Proofs.Text.Control.NextChar
import GWBasic.Proofs.Text.Control.StackErrors

/-! NEXT and RETURN look up the same frame byte before testing any
optional name or line number. An empty stack has its top below 256. -/

namespace GWBasic.Proofs.Text.Control.Stack

open Path
open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas encoded read_put compared compared_ge leading)
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Fragment handler body normalized delimiter)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat}
  {xs ys : Code} {pc dst : Int64} {P : Invariant}


verify_text L.topFrame .. L.topFrame_16
verify_text L.returnSub .. L.findSub_8
verify_text L.nextLoop .. L.seekLoop_8

abbrev topRegs : List XReg := [.X30,.X0,.X8,.X27]

theorem top {n : Nat} (value : CPU.widen (s.read 877) = .ofNat 64 n) (gas : Nat) :
    ∃ t, exec (gas+5) textpc%L.topFrame s = exec gas (CPU.returnPC s .X30) t ∧
      Frame s t topRegs ∧ t.get .X8 = .ofNat 64 (232+n) := by
  rw [more (textstep%L.topFrame s),more (textstep%L.topFrame_4 _),more (textstep%L.topFrame_8 _),
    more (textstep%L.topFrame_12 _),more (textstep%L.topFrame_16 _)]
  simp only [get_put,ite_true,show mask 877 = 877 from rfl,read_put,value,CPU.returnPC,
    reduceCtorEq,ite_false]
  refine ⟨_,rfl,?_,?_⟩
  · keep_registers
  simp [get_put,BitVec.ofNat_add,BitVec.add_comm]

structure Lookup (pc bad ok : Int64) where
  check : Int64
  call : ∀ gas s, exec (gas+1) pc s = exec gas textpc%L.topFrame (s.put .X30 check.toUInt64.toBitVec)
  test : ∀ gas s, exec (gas+2) check s =
    exec gas (if !(compared s .X8 256).ge then bad else ok) (compared s .X8 256)

def find : Lookup textpc%L.findSub textpc%L.noSub textpc%L.findSub_12 :=
  ⟨textpc%L.findSub_4,fun _ _ => more (textstep%L.findSub _),
    fun _ _ => (more (textstep%L.findSub_4 _)).trans (more (textstep%L.findSub_8 _))⟩

def seek : Lookup textpc%L.seekLoop textpc%L.noFor textpc%L.seekLoop_12 :=
  ⟨textpc%L.seekLoop_4,fun _ _ => more (textstep%L.seekLoop _),
    fun _ _ => (more (textstep%L.seekLoop_4 _)).trans (more (textstep%L.seekLoop_8 _))⟩

theorem Lookup.empty {bad ok : Int64} (site : Lookup pc bad ok)
    (h : Active w env shadow loc lines pc s m) (empty : env.stack = []) (gas : Nat) :
    ∃ t u, Active w env shadow loc lines bad t u ∧
      Console.cycle .terminal (gas+8) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let a := s.put .X30 site.check.toUInt64.toBitVec
  have fr : Frame s a topRegs := Frame.refl.put (by decide)
  have link : CPU.returnPC a .X30 = site.check := by unfold CPU.returnPC a;rw [get_put,ite_eq_left rfl]
  have zero : CPU.widen (a.read 877) = .ofNat 64 0 := by
    have size := h.frames.size
    rw [empty] at size
    have byte : a.read 877 = 0 := (bytesAt.cons.mp size).1
    rw [byte];rfl
  obtain ⟨t,run,keep,ptr⟩ := top zero 2
  rw [link,site.test 0 t,compared_ge,ptr,ite_eq_left (by decide)] at run
  have path : exec 8 pc s = exec 0 bad (compared t .X8 256) := (site.call 7 s).trans run
  obtain ⟨u,last,eq⟩ := reach h (fr.trans keep).cmp path gas
  exact ⟨_,u,last,eq⟩

end GWBasic.Proofs.Text.Control.Stack
