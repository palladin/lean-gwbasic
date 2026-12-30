import GWBasic.Proofs.Text.Poke.Source
import GWBasic.Proofs.Text.Evaluation.Atom

/-! The second argument may call functions and poll the keyboard. Its caller retains the offset in X2. -/

namespace GWBasic.Proofs.Text.Poke

open Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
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

open Control.Path (nextRegs)
open Temps (skipCost)
open Screen (mark)
variable {bs : List UInt8} {b : UInt8} {raw : Code} {rs : List XReg}

open Evaluation
open Guest (Lookup)
variable {off : Nat} {tail : Code}


theorem find (h : Focus w env shadow r loc lines last n xs textpc%L.pokeCommand_36 s m)
    (addr : s.get .X2 = .ofNat 64 off) (small : off < 65536)
    (val : CPU.byte (s.get .X17) = b) (enough : 2003610 ≤ gas) :
    Matches (Related P) (write loc lines (rest xs) off b env (env.state w pending) (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 3596
  obtain ⟨a,ha,ka,ea⟩ := h.machine.step (textstep%L.pokeCommand_36 s) (j+3595)
  let t := s.put .X30 textpc%L.pokeCommand_40
  have link : CPU.returnPC t .X30 = textpc%L.pokeCommand_40 := by
    unfold CPU.returnPC t;rw [get_put,ite_eq_left rfl];rfl
  have f : Frame s t [.X30] := Frame.refl.put (by decide)
  have before := h.move f ha ka
  obtain ⟨g,y,u,ge,fy,hu,ku,found,eu⟩ := Guest.find (s:=t) ha before.active.saved.variables
    before.active.saved.persistent.guest ((f.reg _ (by decide)).trans addr) small j
  rw [link] at hu
  rw [ea,eu]
  exact select (before.move fy hu ku) found
    (by rw [fy.reg _ (by decide),f.reg _ (by decide)];exact val) (by omega)

theorem readData (h : Focus w env shadow r loc lines last n xs textpc%L.pokeCommand_28 s m)
    (addr : s.get .X2 = .ofNat 64 off) (small : off < 65536)
    (trim : spaces raw = args xs) (enough : budget {} xs+67 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.read w raw) (data loc lines (rest xs) off))
      (Console.cycle .terminal gas (.running none m)) := by
  apply Evaluation.atom h pending _ trim (dst:=textpc%L.pokeCommand_32) (textstep%L.pokeCommand_28 _) enough
  intro e ys t u k v g used top result pay
  rw [←used.next]
  dsimp only [data]
  apply Coercion.byteCall Control.Repair.correction pending _ top result.result
    (next:=textpc%L.pokeCommand_36) (textstep%L.pokeCommand_32 _) (need:=2003610)
    (by unfold budget at pay;omega) (by decide)
  intro z a i j ready val limit low
  exact find (focus ready) ((ready.saved.reg _ rfl).trans addr) small
    (by rw [val,←Builtin.widen i (by omega),Interactive.Entry.byte_widen]) low

end GWBasic.Proofs.Text.Poke
