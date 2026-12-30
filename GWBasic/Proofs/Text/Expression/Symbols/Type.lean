import GWBasic.Proofs.Text.Expression.Symbols.Select

/-! Consume an explicit suffix, skip spaces, and retain the width for the binding table. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces split_cons space_free size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Token spaces Datum Symbol NumericType wordChar)
open Spec.Session (perform)
open Record (unpack)
open Screen (Aligned)
open Temps (At Count Kept Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas need n a i j p last fuel : Nat} {P : Invariant} {r : Fragment}
  {xs ys zs : Code} {c : Char} {cs ds : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {v : Datum} {pending : Spec.Pending} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat}

open Interactive.Entry (compared compared_ge compared_eq get_compared read_put)
open Control.Path (nextRegs)
variable {bs : List UInt8}

open Calls (Space Slot Link SavedSlots)
variable {ret : Int64} {dim : Bool}


open Interactive.Entry (leading)
verify_text L.skipNameSpace .. L.skipNameSpace

theorem eat (h : Tokens xs) (cur : Cursor last (packed xs) s) :
    ∃ t, Frame s t [.X4] ∧ PointerAt last (packed (after xs)) t ∧
      Path 1 (suffixPC (head xs)) s textpc%L.skipNameSpace t := by
  unfold suffixPC after
  split
  · rename_i test
    obtain ⟨ys,e⟩ := Control.Path.symbol h (b:=head xs) rfl
      (by rcases (suffixByte _).mp test with eq|eq|eq|eq <;> rw [eq] <;> decide)
      (by rcases (suffixByte _).mp test with eq|eq|eq|eq <;> rw [eq] <;> decide)
    generalize head xs = b at e
    subst xs
    exact ⟨_,Frame.refl.put (by decide),PointerAt.drop cur,.step (textstep%L.eatSuffix _)⟩
  · exact ⟨s,.refl,⟨cur.fits,cur.size,cur.data,cur.ptr⟩,.refl⟩

abbrev changes : List XReg := [.X0,.X1,.X4,.X15,.X19,.X27,.X30]

theorem setType (h : At n textpc%L.nameSuffix_4 s m)
    (id : Name r letter cs xs) (cur : Cursor last (packed xs) s)
    (tagged : s.get .X15 = Entry.Packed.width (defaultType env letter)) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t changes ∧ At n textpc%L.skipNameSpace_4 t u ∧
      Cursor last (packed (spaces (after xs))) t ∧ t.get .X15 = tag (symbol env letter cs xs).kind ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+16+leading (packed (after xs))*5) (.running none m) =
        Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,fa,width,path⟩ := dispatch _ tagged cur.head
  obtain ⟨d,fd,ptr,step⟩ := eat id.tail.toTokens (Control.Reference.keep cur fa)
  have f : Frame s d changes := (fa.weaken (by decide)).trans (fd.weaken (by decide))
  obtain ⟨l,y,le,hy,ky,ey⟩ := h.walk (path.add step) (gas+6+leading (packed (after xs))*5)
  obtain ⟨q,rfl⟩ := splitGas l (6+leading (packed (after xs))*5)
  obtain ⟨t,u,ft,last',result,ku,eu⟩ := hy.skip (suffix id).2.2.1 ptr
    (dst:=textpc%L.skipNameSpace_4) (textstep%L.skipNameSpace _) q
  refine ⟨q,t,u,by omega,f.trans (ft.weaken (by decide)),last',result,
    (ft.reg _ (by decide)).trans ((fd.reg _ (by decide)).trans width),ky.trans ku,?_⟩
  rw [show gas+16+leading (packed (after xs))*5 = gas+6+leading (packed (after xs))*5+(9+1)
    by omega,ey,←Nat.add_assoc q,eu]

end GWBasic.Proofs.Text.Expression.Symbols
