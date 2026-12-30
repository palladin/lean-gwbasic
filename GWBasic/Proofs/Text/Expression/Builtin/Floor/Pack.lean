import GWBasic.Proofs.Text.Expression.Builtin.Floor.Route

/-! Carry the integral magnitude through the shared normalise subroutine and back to the function epilogue. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Floor

open Spec (Value)
open Spec.MBF
open Interactive.Entry
open Interactive.Entry.Packed (Normal Storable storable_unpack)

variable {p : Precision} {x : Magnitude} {neg : Bool} {j k n bits : Nat}

open Core AArch64 Interactive
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState XReg)
open Temps (At)
variable {s t : CPU.State} {pc dst : Int64} {gas cost : Nat} {m u : MachineState} {rs : List XReg}

verify_text L.floorPack .. L.floorPack_12
verify_text L.floorSmall .. L.floorSmall_12

abbrev changes : List XReg := [.X30,.X0,.X14,.X17,.X19,.X20,.X21,.X22]

def Result (p : Precision) (x : Magnitude) (neg : Bool) (bound gas : Nat) (m : MachineState) (s : CPU.State) (n : Nat) :=
  ∃ g t u, gas ≤ g ∧ Frame s t changes ∧ At n textpc%L.functionDone t u ∧
    Registers p (rounded p x neg) neg t ∧ CPU.PreservesUpper m.data u.data ∧
    Console.cycle .terminal (gas+bound) (.running none m) = Console.cycle .terminal g (.running none u)

theorem normalize (h : At n pc s m) (data : Data p x neg) (r : Registers p x neg s)
    (hi : x.e < scale p) (a : XReg) (value : (s.get a).toNat = whole p x neg)
    (path : Path 3 pc s textpc%L.normalise
      (((s.put .X17 (s.get a)).put .X21 0).put .X30 dst.toUInt64.toBitVec))
    (back : ∀ q, Block.atInstruction dst q = .ok (.internal,located textpc%L.functionDone q))
    (gas : Nat) (cut : Scan.Extended.region.cut dst = true := by decide +kernel)
    (plain : dst ≠ ImageIndex.pollPC := by decide +kernel) : Result p x neg 346 gas m s n := by
  let q := ((s.put .X17 (s.get a)).put .X21 0).put .X30 dst.toUInt64.toBitVec
  have fq : Frame s q changes := ((Frame.refl.put (by decide)).put (by decide)).put (by decide)
  have link : CPU.returnPC q .X30 = dst := by unfold CPU.returnPC q;rw [get_put,ite_eq_left rfl]
  obtain ⟨l,b,le,hb,kb,xb⟩ := h.walk path (gas+343)
  obtain ⟨j,rfl⟩ := splitGas l 342
  obtain ⟨g,t,le',run,ft,num⟩ := Scan.Extended.Conversion.fromLow
    ((fq.reg _ (by decide)).trans r.number.code) (by simp [q,get_put])
    (show (q.get .X17).toNat = whole p x neg by simp [q,get_put,value]) j
  rw [link] at run
  obtain ⟨d,hd,kd,xd⟩ := scanned hb run cut
  obtain ⟨z,rfl⟩ := splitGas g 1
  obtain ⟨u,last',ku,eq⟩ := hd.step (back t) z plain
  have all := fq.trans (ft.weaken (by decide))
  refine ⟨z,t,u,by omega,all,last',?_,
    kb.trans (kd.trans ku),xb.trans (xd.trans eq)⟩
  rw [below data hi]
  exact ⟨num,(all.reg _ (by decide)).trans r.sign⟩

theorem finish (h : At n pc s m) (data : Data p x neg) (exit : Exit p x neg pc s) (gas : Nat) :
    Result p x neg 346 gas m s n := by
  cases exit with
  | direct r => exact ⟨gas+346,s,m,by omega,.refl,h,r,.refl _,rfl⟩
  | pack r hi val =>
    exact normalize h data r hi .X19 val (dst := textpc%L.floorPack_12)
      (steps% L.floorPack .. L.floorPack_8 from s) (fun q => textstep%L.floorPack_12 q) gas
  | small r lo =>
    have hi : x.e < scale p := by unfold scale;omega
    exact normalize h data r hi .X23 (by rw [r.sign,tiny data lo]) (dst := textpc%L.floorSmall_12)
      (steps% L.floorSmall .. L.floorSmall_8 from s) (fun q => textstep%L.floorSmall_12 q) gas

theorem floating (h : At n textpc%L.floorShift s m) (data : Data p x neg) (r : Registers p x neg s)
    (value : (s.get .X20).toNat = scale p) (gas : Nat) : Result p x neg 357 gas m s n := by
  obtain ⟨pc,a,fa,exit,path⟩ := route data r value
  obtain ⟨l,b,le,hb,kb,xb⟩ := h.walk path (gas+346)
  obtain ⟨j,rfl⟩ := splitGas l 346
  obtain ⟨g,t,u,le',ft,last',result,ku,eq⟩ := finish hb data exit j
  exact ⟨g,t,u,by omega,(fa.weaken (by decide)).trans ft,last',result,kb.trans ku,xb.trans eq⟩

end GWBasic.Proofs.Text.Expression.Builtin.Floor
