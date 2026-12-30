import GWBasic.Proofs.Text.Expression.Binary.ReloadString
import GWBasic.Proofs.Interactive.Conversion.Storage

/-! Execute the call to readPacked for the saved operand, using the slot invariant for strings. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Binary

open Spec (Op Relation)
open Spec.Expression (infix? Infix)
open Incoming (priority)
open Interactive.Entry.Store (tag)
open Interactive.Entry.Flow (head_cons size_cons)
variable {op : Infix} {zs tail : Code} {x y : Token}

open Interactive.Entry (Writes compared compared_eq get_compared get_write byte_widen)
open Control.Path (exec nextRegs)
open Control.Path renaming more → silent
open ImageIndex (opcode codeSize)
variable {i : Nat} {word : Word}

open Interactive.Entry.Packed (width clobbered)
open Interactive.Entry.Packed renaming bytes → byteCount
variable {left right : Datum} {value : Spec.Value}


open Interactive.Entry.Packed (loadRegs)

theorem reload (h : At n textpc%L.sumReduce_48 s m)
    (len : s.get .X15 = .ofNat 64 (count left)) (pos : s.get .X19 = .ofNat 64 i)
    (fit : i + count left ≤ 65536) (buf : bytesAt s i (payload left word))
    (strings : ∀ str, left = .str str → StringAt m.data word str ∧ st.floor ≤ word.toNat ∧ word.toNat < a)
    (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t (.X30 :: loadRegs) ∧ At n textpc%L.sumReduce_52 t u ∧
      CPU.PreservesUpper m.data u.data ∧ ValueAt st.floor a t u.data left ∧
      Console.cycle .terminal (gas+60) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨b,atB,kb,x⟩ := h.step (textstep%L.sumReduce_48 s) (gas+59)
  let q := s.put .X30 textpc%L.sumReduce_52
  have fr : Frame s q [.X30] := Frame.refl.put (by decide)
  have size := (fr.reg .X15 (by decide)).trans len
  have ptr := (fr.reg .X19 (by decide)).trans pos
  have data := buf.same fr.mem
  cases left with
  | num v =>
    obtain ⟨g,t,le,path,ft,_,held⟩ := Interactive.Entry.Scan.Extended.Packed.readNumber
      (s := s) (v := storageValue v) gas textpc%L.sumReduce_52
      (by rw [storageValue_kind];exact fit) (by rw [storageValue_kind];exact len) pos buf
    have final : Interactive.Entry.Scan.Extended.region.cut textpc%L.sumReduce_52 = true := by decide +kernel
    obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region := Interactive.Entry.Scan.Extended.region)
      atB.rep (path.trans (Block.exit final g t))
    exact ⟨g,t,u,le,ft,⟨rep,atB.area.upper kept⟩,kb.trans kept,
      ⟨.num ((Interactive.Entry.Conversion.storage v).mp held),fun _ => nofun⟩,x.trans same⟩
  | str str =>
    obtain ⟨slot,limits⟩ := strings str rfl
    obtain ⟨t,u,ft,reg,last,ku,y⟩ := reloadString atB size ptr fit
      (bytesAt.cons.mp data).1 slot.slot (gas+54)
    unfold CPU.returnPC at last
    rw [get_put,ite_eq_left rfl] at last
    have tag : t.get .X15 = 1 := (ft.reg _ (by decide)).trans size
    have kept := kb.trans ku
    refine ⟨gas+54,t,u,by omega,(fr.weaken (by decide)).trans (ft.weaken (by decide)),last,
      kept,⟨.str tag ?_,fun _ _ => ?_⟩,x.trans y⟩
    · rw [reg];exact slot.keep kept
    · rw [reg];exact limits

end Binary

end GWBasic.Proofs.Text.Expression
