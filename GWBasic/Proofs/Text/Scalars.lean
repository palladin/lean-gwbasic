import GWBasic.Proofs.Text.ResetMemory
import GWBasic.Proofs.Interactive.Store.Commit
import GWBasic.Proofs.Text.Accept

/-! Compose the full-width text reset with the shared scalar loop.
The BL at edited fixes the return address. -/

namespace GWBasic.Proofs.Text.Zero

open Core AArch64 Interactive
open Interactive.Entry (located get_put splitGas)
open Interactive.Entry.Store.Extended
open Kraken.AArch64 (MachineState)

verify_text L.edited .. L.edited_4

variable {s t : CPU.State} {ls : List Spec.Line} {n : Nat} {m : MachineState}

abbrev Wiped (s t : CPU.State) := Interactive.Entry.Writes (cpu s) t 512 zeros clearRegs

theorem cpu_get (s : CPU.State) (r : Kraken.AArch64.XReg) :
    (cpu s).get r = (s.put .X27 912).get r := rfl

theorem wipe {pc : Int64} (rep : Block.Represents (located textpc%L.clearVariables s) m)
    (base : m.data.regs.X26 = 65536) (slots : Slots m.data) (gas : Nat)
    (link : CPU.returnPC s .X30 = pc) (cut : region.cut pc = true) :
    ∃ t u, Block.Represents (located pc t) u ∧ Wiped s t ∧ Changed m.data u.data ∧
      Console.cycle .terminal (gas+1828) (.running none m) =
      Console.cycle .terminal gas (.running none u) := by
  obtain ⟨start,extended⟩ := reset rep base slots (gas+1823)
  obtain ⟨t,path,wr⟩ := clearVariables gas (cpu s)
  have lr : CPU.returnPC (cpu s) .X30 = pc := by
    rw [CPU.returnPC,cpu_get,get_put,ite_eq_right (by decide)]
    exact link
  rw [lr] at path
  obtain ⟨u,actual,kept,_,scalar⟩ := Block.reaches start (path.trans (Block.exit cut gas t))
  exact ⟨t,u,actual,wr,(changed _).after kept,extended.trans scalar⟩

theorem Wiped.saved (wr : Wiped s t)
    (fits : (records ls).length ≤ 60300) (current : s.get .X9 = .ofNat 64 n)
    (ptr : s.get .X11 = .ofNat 64 (1024 + (records ls).length))
    (program : bytesAt s 1024 (records ls)) (inactive : bytesAt s 876 [0]) :
    Stored {lines := ls,current := n} t ∧
      t.get .X11 = .ofNat 64 (1024 + Spec.used ls) ∧ bytesAt t 912 defaults := by
  have room : 512 + zeros.length = 876 := by rw [zeros, List.length_replicate]
  have bound : 1024 + (records ls).length ≤ 65536 := by omega
  have listing := outside program bound (.inr (by decide))
  have idle := outside inactive (by decide) (.inl (by decide))
  have now : t.get .X9 = .ofNat 64 n := by
    rw [wr.reg _ (by decide),cpu_get]
    simp [get_put,current]
  have limit : t.get .X11 = .ofNat 64 (1024 + (records ls).length) := by
    rw [wr.reg _ (by decide),cpu_get]
    simp [get_put,ptr]
  refine ⟨Interactive.Entry.Store.fresh fits now limit
      (wr.preserve (by omega) listing bound (.inr (by omega)))
      (wr.preserve (by omega) idle (by decide) (.inr (by omega))) (wr.bytes (by omega)), ?_,
    wr.preserve (by omega) (default_types _) (by decide) (.inr (by omega))⟩
  rw [← program_size]
  exact limit

theorem clear (w : Written ls n s)
    (rep : Block.Represents (located textpc%L.edited s) m)
    (base : m.data.regs.X26 = 65536) (slots : Slots m.data) (gas : Nat) :
    ∃ t u, Block.Represents (located textpc%L.accept t) u ∧
      Stored {lines := ls, current := n} t ∧
      t.get .X11 = .ofNat 64 (1024 + Spec.used ls) ∧
      bytesAt t 912 defaults ∧ Changed m.data u.data ∧
      Console.cycle .terminal (gas + 1830) (.running none m) =
      Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a, call, called, upper⟩ := Block.single rep
    (by change (textpc%L.edited : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%L.edited s)
  let v := s.put .X30 textpc%L.edited_4
  have lr : CPU.returnPC v .X30 = textpc%L.edited_4 := by
    rw [CPU.returnPC]; unfold v; rw [get_put,ite_eq_left rfl]; rfl
  obtain ⟨t,ret,ready,wr,reset,scalar⟩ := wipe (s := v) called
    (upper.base.trans base) (slots.keep upper) (gas+1) lr (by decide +kernel)
  obtain ⟨stored,limit,types⟩ := Wiped.saved (ls := ls) (n := n) wr w.fits
    (by simp [v,get_put,w.current]) (by simp [v,get_put,w.limit,start])
    (w.listing.same rfl) (w.idle.same rfl)
  obtain ⟨u, branch, prompt, kept⟩ := Block.single ready
    (by change (textpc%L.edited_4 : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%L.edited_4 t)
  refine ⟨t, u, prompt, stored, limit, types, (reset.before upper).after kept, ?_⟩
  have first : Console.cycle .terminal (gas+1830) (.running none m) =
      Console.cycle .terminal (gas+1829) (.running none a) := by
    rw [Block.physical_eq, Block.physical_eq, Block.physical, advance, call]
    rfl
  refine first.trans (scalar.trans ?_)
  rw [Block.physical_eq, Block.physical_eq, Block.physical, advance, branch]
  rfl

end GWBasic.Proofs.Text.Zero
