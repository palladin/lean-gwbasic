import GWBasic.Proofs.Text.Print.Using.Exponent

/-! Promote an integer through the real conversion routine before formatting. The register value represents the exact integer, including the magnitude of -32768. -/

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas encoded Scratch)
open Control.Path (exec more)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width len : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg} {cs ds : List Char} {c : Char}
  {v : Spec.Value} {neg : Bool} {d e : MachineData} {p q : Word}
open Entry (Writes get_write)
open Expression.Builtin.Str (fixed)
variable {z : Nat} {a : CPU.State}
open Expression.Calls (Space Slot)
open Spec.Text (Field)
variable {fmt : Field}
open Spec.MBF (Precision Magnitude decimalDigits)
open Entry (widthCode)
open Entry.Scan.Extended.Format
variable {prec : Precision} {x : Magnitude} {power : Int}

open Entry.Packed (Number Holds Storable Normal)
open Entry.Scan.Extended.Conversion (intBound fromLow fromSmall)


verify_text L.usingItem .. L.usingItem_24

structure Source (s : CPU.State) (v : Spec.Value) : Prop where
  sign : s.get .X23 = Entry.Packed.signWord v.negative
  number : ∃ prec x, Number prec x s ∧ Storable prec x ∧ ∀ places,
    amount v places = decimal prec x places

abbrev convertRegs : List XReg := .X30 :: .X8 :: Entry.Conversion.regs

open Entry.Scan.Extended.Conversion in
private theorem promote {i : Int16} (val : Holds s (.integer i))
    (code : s.get .X8 = 4) (link : CPU.returnPC s .X30 = textpc%L.usingFloat) :
    ∃ t, Path 351 textpc%L.convert s textpc%L.usingFloat t ∧ Frame s t Entry.Conversion.regs ∧
      Source t (.integer i) := by
  obtain ⟨j,r,le,first,fr⟩ := Entry.Scan.Extended.Conversion.select (v:=.integer i)
    (kind:=.single) val.width_eq code 345
  obtain ⟨l,rfl⟩ := splitGas j 345
  let a := (r.put .X15 (r.get .X8)).put .X21 0
  have fa : Frame r a [.X15,.X21] := (Frame.refl.put (by decide)).put (by decide)
  have input := val.frame fr
  obtain ⟨g,t,fuel,run,ft,num⟩ := fromLow (s:=a) (p:=.single) (n:=i.toInt.natAbs)
    (by simp [a,get_put,fr.reg .X8 (by decide),code,widthCode]) (by simp [a,get_put])
    (by rw [fa.reg _ (by decide),input.2.2]) l
  have ret : CPU.returnPC a .X30 = textpc%L.usingFloat := by
    rw [CPU.returnPC,fa.reg _ (by decide),fr.reg _ (by decide)];exact link
  rw [ret] at run
  have path : Entry.Scan.Extended.exec 351 textpc%L.convert s =
      Entry.Scan.Extended.exec g textpc%L.usingFloat t := by
    apply first.trans
    change Entry.Scan.Extended.exec (l+345) textpc%L.promoteInteger r = _
    rw [Entry.Scan.Extended.more (textstep%L.promoteInteger _),
      Entry.Scan.Extended.more (textstep%L.promoteInteger_4 _),
      Entry.Scan.Extended.more (textstep%L.promoteInteger_8 _)]
    exact run
  have all : Frame s t Entry.Conversion.regs := (fr.weaken (by decide)).trans
    ((fa.weaken (by decide)).trans (ft.weaken (by decide)))
  exact ⟨t,Path.segment path (by omega),all,(ft.reg _ (by decide)).trans
    ((fa.reg _ (by decide)).trans input.1),.single,_,num,(fromSmall _ (intBound i)).1,integer i⟩

theorem convert (val : Holds s v) :
    ∃ t, Path 355 textpc%L.usingItem_12 s textpc%L.usingFloat t ∧ Frame s t convertRegs ∧ Source t v := by
  let a := compared s .X15 2
  have fr : Frame s a [] := Frame.refl.cmp
  have test := steps% L.usingItem_12 .. L.usingItem_16 from s
  cases v with
  | integer i =>
    rw [ite_eq_right (by rw [compared_eq,val.2.1];decide)] at test
    let r := (a.put .X8 4).put .X30 textpc%L.usingFloat
    have link : Frame s r [.X8,.X30] := ((fr.weaken (by decide)).put (by decide)).put (by decide)
    obtain ⟨t,path,ft,result⟩ := promote (val.frame link) (by simp [r,get_put])
      (by simp [CPU.returnPC,r,get_put];rfl)
    exact ⟨t,(test.add (steps% L.usingItem_20 .. L.usingItem_24 from a)).add path,
      (link.weaken (by decide)).trans (ft.weaken (by decide)),result⟩
  | single f | double f =>
    rw [ite_eq_left (by rw [compared_eq,val.width_eq,Spec.Value.kind];decide)] at test
    exact ⟨a,test.extend (by decide),fr.weaken (by decide),(fr.reg _ (by decide)).trans val.1,
      _,_,(val.frame fr).2,Entry.Packed.storable_unpack _ _ f.bits.toNat_lt,fun _ => rfl⟩

end GWBasic.Proofs.Text.Print.Using
