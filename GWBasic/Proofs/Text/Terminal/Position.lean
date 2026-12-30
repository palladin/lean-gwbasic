import GWBasic.Proofs.Text.Terminal.Parameter

/-! Serialize the three nonempty coordinate forms of LOCATE, or skip movement when both coordinates are omitted. -/

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
variable {vs : Args} {key : Setting} {v : Datum}
open Interactive.Entry.Flow (packed head size splitArgs)
open Expression (args rest budget)
open Spec.Session (perform lift)
open Interactive.Entry.Test (Case Checks)
open Evaluation (Focus)
open Interactive.Entry.Store.Extended (CodeOK)
open Statement (Rest delimiter)
open Interactive.Entry (encoded encoded_append output_match)
variable {rs : List XReg} {newEnv : Runtime}
open Interactive.Entry.Extended.Diagnostic (Message region exec more)
open Interactive.Entry.Display.Extended (unsignedRegs)
open Interactive.Entry.Flow (output_append)
variable {col row vis : Option Nat}


def positionText (row col : Option Nat) : String :=
  match row,col with
  | some i,some j => "\x1b[" ++ toString i ++ ";" ++ toString j ++ "H"
  | some i,none => "\x1b[" ++ toString i ++ "d"
  | none,some j => "\x1b[" ++ toString j ++ "G"
  | none,none => ""

def movement (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) (row col vis : Option Nat) :=
  output (encoded (positionText row col)) (placed w env pending loc lines xs col vis)

theorem columnOnly (h : Ending w env shadow r loc lines last xs textpc%L.onlyColumn s m)
    (buf : Coordinates s none col vis) (ok : validColumn col) (enough : 1400114 ≤ gas) :
    Matches (Related P) (movement w env pending loc lines xs none col vis)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,next,run⟩ := h.optional buf.colSmall buf.colValue (textstep%L.onlyColumn _)
    (fun t => textstep%L.onlyColumn_4 t) k
  rw [run,movement]
  have fr : Frame s (compared s .X5 256) [] := Frame.refl.cmp
  cases col with
  | none => exact shape next (buf.keep fr) ok (by omega)
  | some j =>
    rw [ite_eq_right (by simp)] at next
    obtain ⟨g,rfl⟩ := splitGas k 84
    obtain ⟨i,t,u,le,f,after,path⟩ := next.parameter colOpen (buf.colSmall j rfl) (reg:=.X5)
      (dst:=textpc%L.onlyColumn_32) buf.colValue (fun x => textstep%L.onlyColumn_24 x)
      (fun x => textstep%L.onlyColumn_28 x) g
    obtain ⟨q,rfl⟩ := splitGas i 3
    obtain ⟨v,b,keep,done,out⟩ := after.literal colClose q
    rw [positionText,encoded_append,encoded_append,output_append,output_append]
    erw [path,out]
    exact output_match _ (output_match _ (output_match _ (shape done
      (((buf.keep fr).keep f).keep keep) ok (by omega))))

def rowSuffix (col : Option Nat) : String :=
  match col with
  | none => "d"
  | some j => ";" ++ toString j ++ "H"

theorem afterRow (h : Ending w env shadow r loc lines last xs textpc%L.checkRow_44 s m)
    (buf : Coordinates s row col vis) (ok : validColumn col) (enough : 1400112 ≤ gas) :
    Matches (Related P) (output (encoded (rowSuffix col)) (placed w env pending loc lines xs col vis))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,next,run⟩ := h.optional buf.colSmall buf.colValue (textstep%L.checkRow_44 _)
    (fun t => textstep%L.checkRow_48 t) k
  rw [run]
  have fr : Frame s (compared s .X5 256) [] := Frame.refl.cmp
  cases col with
  | none =>
    exact closeAt next (buf.keep fr) ok rowClose (fun t => textstep%L.rowOnly_8 t)
      (by change 1400029 ≤ k;omega)
  | some j =>
    rw [ite_eq_right (by simp)] at next
    obtain ⟨g,rfl⟩ := splitGas k 81
    obtain ⟨i,t,u,le,f,after,path⟩ := next.parameter separator (buf.colSmall j rfl) (reg:=.X5)
      (dst:=textpc%L.checkRow_68) buf.colValue (fun x => textstep%L.checkRow_60 x)
      (fun x => textstep%L.checkRow_64 x) g
    rw [rowSuffix,encoded_append,encoded_append,output_append,output_append]
    erw [path]
    exact output_match _ (output_match _ (closeAt after ((buf.keep fr).keep f) ok bothClose
      (fun t => textstep%L.checkRow_76 t) (by change 1400029 ≤ i;omega)))

theorem withRow (h : Ending w env shadow r loc lines last xs textpc%L.checkRow_20 s m)
    (buf : Coordinates s (some i) col vis) (ok : validColumn col) (enough : 1400196 ≤ gas) :
    Matches (Related P) (movement w env pending loc lines xs (some i) col vis)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 84
  obtain ⟨j,t,u,le,f,after,path⟩ := h.parameter rowOpen (buf.rowSmall i rfl) (reg:=.X3)
    (dst:=textpc%L.checkRow_44) buf.rowValue (fun x => textstep%L.checkRow_36 x)
    (fun x => textstep%L.checkRow_40 x) k
  have eq : positionText (some i) col = "\x1b[" ++ toString i ++ rowSuffix col := by
    cases col <;> simp [positionText,rowSuffix,String.append_assoc]
  rw [movement,eq,encoded_append,encoded_append,output_append,output_append]
  erw [path]
  exact output_match _ (output_match _ (afterRow after (buf.keep f) ok (by omega)))

end GWBasic.Proofs.Text.Terminal
