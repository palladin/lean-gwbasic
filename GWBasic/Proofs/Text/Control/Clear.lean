import GWBasic.Proofs.Text.Control.Live
import GWBasic.Proofs.Text.Statement.New

/-! RUN clears the frame-depth byte before falling through to the
same scalar and text reset used by NEW and numbered program edits. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry.Store.Extended (records zeros)
open Interactive.Entry (Frame located get_put get_write splitGas)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Spec.Environment} {s : CPU.State}
  {m : MachineState} {entry pc : Int64}

def fresh (w : Spec.Workspace) : Spec.Workspace := {w with vars := []}

theorem fresh_table (h : Table w shadow) : Table (fresh w) (fresh shadow) :=
  ⟨⟨h.valid.toListing,h.valid.size,h.valid.order,h.valid.current,h.valid.plain⟩,h.current,h.rows⟩

namespace Clear

verify_text L.clearRun .. L.clearRun_12

def region : Block.Region where
  cut pc := pc == textpc%L.clearVariables

noncomputable def exec := Block.exec region

theorem more {gas pc dst s t}
    (h : Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Block.more h inside (fun _ impossible => False.elim impossible)

def reset (s : CPU.State) := (((s.put .X0 877).put .X27 877).put .X0 0).write 877 0

theorem prepare (s : CPU.State) (gas : Nat) :
    exec (gas+4) textpc%L.clearRun s = Block.stop gas (located textpc%L.clearVariables (reset s)) := by
  rw [more (textstep%L.clearRun _), more (textstep%L.clearRun_4 _), get_put, ite_eq_left rfl,
    more (textstep%L.clearRun_8 _), more (textstep%L.clearRun_12 _), get_put,ite_eq_right (by decide),
    get_put, ite_eq_left rfl, get_put, ite_eq_left rfl]
  exact Block.exit (region := region) (pc := textpc%L.clearVariables) (by decide +kernel) _ _

abbrev changes : List XReg := [.X0,.X19,.X20,.X27,.X30]

theorem call (live : Live w env shadow entry s m)
    (bl : Block.atInstruction entry s = .ok (.internal,located textpc%L.clearRun
      (s.put .X30 pc.toUInt64.toBitVec))) (gas : Nat)
    (ordinary : entry ≠ ImageIndex.pollPC := by decide +kernel)
    (cut : Interactive.Entry.Store.Extended.region.cut pc = true := by decide +kernel) :
    ∃ t u, Live (fresh w) env.clear (fresh shadow) pc t u ∧ bytesAt t 877 [0] ∧
      (∀ r ∉ changes, t.get r = s.get r) ∧
      Console.cycle .terminal (gas+1833) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let a := s.put .X30 pc.toUInt64.toBitVec
  obtain ⟨b,step,first,upper⟩ := Block.single live.here.rep ordinary bl
  obtain ⟨d,rep,kept,_,path⟩ := Block.reaches first (prepare a (gas+1828))
  have before := upper.trans kept
  have link : CPU.returnPC (reset a) .X30 = pc := by
    unfold CPU.returnPC reset a
    simp only [get_write,get_put,ite_eq_right (by decide : XReg.X0 ≠ .X30),
      ite_eq_right (by decide : XReg.X27 ≠ .X30)]
    rfl
  obtain ⟨t,u,actual,wr,changed,clear⟩ := Zero.wipe rep
    (before.base.trans live.here.base) (live.saved.variables.slots.keep before) gas link cut
  have memory := changed.before before
  have fit := live.stored.capacity
  rw [←program_size] at fit
  have list : bytesAt (reset a) 1024 (records shadow.lines) :=
    ((live.stored.listing.write (by omega) (by decide : 877 < 65536) (.inl (by decide))
      (b := 0)).same rfl)
  have idle : bytesAt (reset a) 876 [0] :=
    (live.stored.idle.write (by decide) (by decide : 877 < 65536) (.inr (by decide))
      (b := 0)).same rfl
  have regs (r : XReg) (free : r ∉ changes) : (reset a).get r = s.get r := by
    simp only [changes,List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    simp [reset,a,get_put,get_write,Ne.symm free.1,Ne.symm free.2.2.2.1,Ne.symm free.2.2.2.2]
  obtain ⟨stored,limit,types⟩ := Zero.Wiped.saved wr fit ((regs _ (by decide)).trans live.stored.current)
    ((regs _ (by decide)).trans live.limit) list idle
  have next : Live (fresh w) env.clear (fresh shadow) pc t u :=
    ⟨live.saved.cleared stored (fresh_table live.saved.table) rfl types memory,stored,
     by rw [←program_size] at limit;exact limit,
     ⟨actual,memory.base.trans live.here.base,memory.stack.trans live.here.stack,
       (memory.memory _ _ (by decide) (by decide) (by decide) (by decide)).trans live.here.slot,
       ⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩⟩
  have empty : bytesAt (reset a) 877 [0] := by
    rw [bytesAt.cons]
    exact ⟨by simp [reset,CPU.State.write,CPU.State.read],bytesAt.nil⟩
  have bound : 512 + zeros.length = 876 := by rw [zeros,List.length_replicate]
  refine ⟨t,u,next,wr.preserve (by omega) (Zero.outside empty (by decide) (.inl (by decide)))
    (by decide) (.inr (by omega)),?_,(Statement.internal_cycle step _).trans (path.trans clear)⟩
  intro r hr
  rw [wr.reg _ (fun h => hr (by exact (show Interactive.Entry.Store.Extended.clearRegs ⊆ changes by decide) h))]
  rw [Zero.cpu_get,get_put,ite_eq_right (by rintro rfl; exact hr (by decide)),regs _ hr]

end Clear
end GWBasic.Proofs.Text.Control
