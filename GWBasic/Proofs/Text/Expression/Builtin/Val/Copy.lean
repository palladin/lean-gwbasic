import GWBasic.Proofs.Text.Expression.Builtin.Val.Buffer

/-! Copy a complete VAL argument from its string slot and read its first nonblank byte. -/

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

namespace Builtin
open Screen (mark)
open Statement (spelling)
open Interactive.Entry.Flow (head_cons)
variable {next : Int64} {rs : List XReg} {zs tail : Code}

variable {f : Fn}

open Calls (Link Space Slot SavedSlots)
open Temps (skipCost)
open Control.Path (nextRegs)
variable {c : Context st dst f} {target : Int64}
variable {done : Action.Done Datum} {x : String} {i : Word}


namespace Val
open Interactive.Entry (Scratch encoded)


verify_text L.parseValue .. L.parseValue

theorem copy (h : Top w env shadow r loc lines last target st n xs textpc%L.parseValue_12 s m)
    (slot : StringAt m.data i x) (ptr : s.get .X17 = address i) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Memory s t ∧ At n textpc%L.valueStart_12 t u ∧
      InputAt t 0 ((Variables.chars x).filter takeByte) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3068) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let q := s.put .X8 (CPU.widen x.length.toUInt8)
  let y := q.put .X2 0
  let z := y.put .X3 0
  have fr : Frame s z [.X8,.X2,.X3] := ((Frame.refl.put (by decide)).put (by decide)).put (by decide)
  obtain ⟨a,ha,ka,ea⟩ := lengthByte h slot ptr .X8 (gas+3067)
  obtain ⟨b,hb,kb,eb⟩ := ha.step (textstep%L.parseValue_16 q) (gas+3066)
  obtain ⟨d,hd,kd,ed⟩ := hb.step (textstep%L.parseValue_20 y) (gas+3065)
  have old := ka.trans (kb.trans kd)
  have init : Span z d.data i x 0 [] := by
    refine ⟨slot.keep old,Nat.zero_le _,Nat.le_refl _,(fr.reg _ (by decide)).trans ptr,?_,?_,?_,bytesAt.nil⟩
    all_goals simp [q,y,z,get_put,widen _ slot.short]
  let base := gas+3063-12*x.length
  have small := slot.short
  obtain ⟨l,p,v,le,mem,hv,end',kv,ev⟩ := loop hd init base
  rw [show base+12*(x.length-0)+2 = gas+3065 by unfold base;omega] at ev
  obtain ⟨j,rfl⟩ := splitGas l 3
  obtain ⟨t,u,mem',last',buf,ku,eu⟩ := start hv end' j
  simp only [List.drop_zero,List.nil_append] at buf
  exact ⟨j,t,u,by unfold base at le;omega,(Memory.frame fr).trans (mem.trans mem'),
    last',buf,old.trans (kv.trans ku),ea.trans (eb.trans (ed.trans (ev.trans eu)))⟩

end Val

end Builtin

end GWBasic.Proofs.Text.Expression
