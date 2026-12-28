import GWBasic.Proofs.Interactive.Frame

/-! A consecutive sequence of byte stores, usable for both the
token buffer and typed variables. The memory equation also specifies
preservation at every address outside the written interval. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.AArch64
open Kraken.AArch64 (XReg)

def fill (mem : CPU.Memory) (a : Nat) : List UInt8 → CPU.Memory
  | [] => mem
  | b :: bs => fill (mem.insert (mask (.ofNat 64 a)) b) (a+1) bs

theorem fill_append (mem : CPU.Memory) (a : Nat) (bs cs : List UInt8) :
    fill mem a (bs ++ cs) = fill (fill mem a bs) (a+bs.length) cs := by
  induction bs generalizing mem a with
  | nil => rfl
  | cons b bs ih =>
    rw [List.cons_append, fill, ih, fill, List.length_cons]
    rw [show a+1+bs.length = a+(bs.length+1) by omega]

structure Writes (s t : CPU.State) (a : Nat) (bs : List UInt8) (regs : List XReg) : Prop where
  mem : t.mem = fill s.mem a bs
  reg : ∀ r : XReg, r ∉ regs → t.get r = s.get r

namespace Writes
variable {s t u : CPU.State} {a : Nat} {bs cs : List UInt8} {rs : List XReg}

theorem before (h : Writes t u a bs rs) (fr : Frame s t rs) : Writes s u a bs rs :=
  ⟨by rw [h.mem, fr.mem], fun r hr => (h.reg r hr).trans (fr.reg r hr)⟩

theorem after (h : Writes s t a bs rs) (fr : Frame t u rs) : Writes s u a bs rs :=
  ⟨fr.mem.trans h.mem, fun r hr => (fr.reg r hr).trans (h.reg r hr)⟩

theorem join (h : Writes s t a bs rs) (next : Writes t u (a+bs.length) cs rs) :
    Writes s u a (bs ++ cs) rs :=
  ⟨by rw [next.mem, h.mem, fill_append], fun r hr => (next.reg r hr).trans (h.reg r hr)⟩

theorem weaken {more : List XReg} (h : Writes s t a bs rs) (sub : rs ⊆ more) :
    Writes s t a bs more :=
  ⟨h.mem, fun r keep => h.reg r (fun touched => keep (sub touched))⟩

theorem byte (b : UInt8) : Writes s (s.write (.ofNat 64 a) b) a [b] rs :=
  ⟨rfl, fun _ _ => rfl⟩

theorem ret (h : Writes s t a bs rs) (keep : XReg.X30 ∉ rs := by decide) :
    CPU.returnPC t .X30 = CPU.returnPC s .X30 := by
  rw [CPU.returnPC, CPU.returnPC, h.reg _ keep]

end Writes

theorem Frame.ret {s t : CPU.State} {rs : List XReg} (fr : Frame s t rs)
    (keep : XReg.X30 ∉ rs := by decide) :
    CPU.returnPC t .X30 = CPU.returnPC s .X30 := by
  rw [CPU.returnPC, CPU.returnPC, fr.reg _ keep]

end GWBasic.Proofs.Interactive.Entry
