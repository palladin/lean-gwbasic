import GWBasic.Proofs.Text.Terminal.Parameter
import GWBasic.Proofs.Text.Terminal.Limit
import GWBasic.Proofs.Text.Terminal.ReadWidth

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Interactive.Entry (Frame compared splitGas encoded encoded_append output_match)
open Kraken.AArch64 (MachineData MachineState XReg)
open Spec (Code Datum)
open Statement (Fragment)
open Interactive.Entry.Flow (output_append)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {dst : Int64} {loc : Option Nat} {lines : List Spec.Line} {gas i j a last : Nat}
  {b : UInt8} {q : Word} {xs : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {reg : XReg} {vs : Args} {v : Datum} {col row vis : Option Nat}

/-! Serialize the three nonempty coordinate forms of LOCATE, or skip movement when both coordinates are omitted. -/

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

/-! A missing row selects the column-only form. An explicit row must be between 1 and 25. -/

def coordinate (limit : Nat) (arg : Option Nat) : Bool :=
  arg.all (fun r => r > 0 && r ≤ limit)

def rowResult (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) (row col vis : Option Nat) :=
  if coordinate 25 row then movement w env pending loc lines xs row col vis
  else failure w env pending loc

theorem checkRow (h : Ending w env shadow r loc lines last xs textpc%L.checkRow s m)
    (buf : Coordinates s row col vis) (ok : validColumn col) (enough : 1400201 ≤ gas) :
    Matches (Related P) (rowResult w env pending loc lines xs row col vis)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,next,run⟩ := h.optional buf.rowSmall buf.rowValue (textstep%L.checkRow _)
    (fun t => textstep%L.checkRow_4 t) k
  rw [rowResult,run]
  have fr : Frame s (compared s .X3 256) [] := Frame.refl.cmp
  cases row with
  | none => exact columnOnly next (buf.keep fr) ok (by omega)
  | some i =>
    have small : i ≤ 256 := buf.rowSmall.le
    have value : (compared s .X3 256).get .X3 = .ofNat 64 i := buf.rowValue
    rw [ite_eq_right (by simp)] at next
    obtain ⟨g,rfl⟩ := splitGas k 1
    obtain ⟨b,nonzero,eq⟩ := next.nonzero small value (textstep%L.checkRow_8 _) g
    rw [eq]
    by_cases zero : i = 0
    · subst i
      exact nonzero.illegal (by omega)
    rw [ite_eq_right zero] at nonzero
    obtain ⟨q,rfl⟩ := splitGas g 2
    obtain ⟨c,last,step⟩ := nonzero.maximum small value (j:=25) (by decide)
      (textstep%L.checkRow_12 _) rfl (fun x => textstep%L.checkRow_16 x) q
    rw [step]
    by_cases large : 25 < i
    · rw [ite_eq_left large] at last
      rw [ite_eq_right (by simp [coordinate];omega)]
      exact last.illegal (by omega)
    · rw [ite_eq_right large] at last
      rw [ite_eq_left (by simp [coordinate];omega)]
      exact withRow last (buf.keep fr.cmp) ok (by omega)

/-! Compare the column against the width read from the running interpreter, including the default value at boot. -/

def columnResult (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) (row col vis : Option Nat) :=
  if coordinate env.width col then rowResult w env pending loc lines xs row col vis
  else failure w env pending loc

theorem checkColumn (h : Ending w env shadow r loc lines last xs textpc%L.checkColumn s m)
    (buf : Coordinates s row col vis) (enough : 1400211 ≤ gas) :
    Matches (Related P) (columnResult w env pending loc lines xs row col vis)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,next,run⟩ := h.optional buf.colSmall buf.colValue (textstep%L.checkColumn _)
    (fun t => textstep%L.checkColumn_4 t) k
  rw [columnResult,run]
  have fr : Frame s (compared s .X5 256) [] := Frame.refl.cmp
  cases col with
  | none => exact checkRow next (buf.keep fr) (by simp [validColumn]) (by omega)
  | some i =>
    have small : i ≤ 256 := buf.colSmall.le
    have value : (compared s .X5 256).get .X5 = .ofNat 64 i := buf.colValue
    rw [ite_eq_right (by simp)] at next
    obtain ⟨g,rfl⟩ := splitGas k 1
    obtain ⟨b,nonzero,eq⟩ := next.nonzero small value (textstep%L.checkColumn_8 _) g
    rw [eq]
    by_cases zero : i = 0
    · subst i
      exact nonzero.illegal (by omega)
    rw [ite_eq_right zero] at nonzero
    obtain ⟨q,rfl⟩ := splitGas g 5
    obtain ⟨f,t,c,le,active,keep,num,path⟩ := readWidth nonzero.active (dst:=textpc%L.checkColumn_16)
      (textstep%L.checkColumn_12 _) q
    have limit := widthBound active.saved.persistent
    obtain ⟨z,rfl⟩ := splitGas f 2
    obtain ⟨d,last,step⟩ := (nonzero.move keep active).maximum small
      ((keep.reg _ (by decide)).trans value) (j:=env.width) (by omega)
      (textstep%L.checkColumn_16 _) (by simpa using num) (fun x => textstep%L.checkColumn_20 x) z
    rw [path,step]
    by_cases large : env.width < i
    · rw [ite_eq_left large] at last
      rw [ite_eq_right (by simp [coordinate];omega)]
      exact last.illegal (by omega)
    · rw [ite_eq_right large] at last
      rw [ite_eq_left (by simp [coordinate];omega)]
      exact checkRow last ((buf.keep fr).keep keep.cmp) (by
        intro j eq; cases eq;omega) (by omega)

/-! Validate the optional visibility flag before either coordinate. Invalid arguments produce no cursor output. -/

def locateResult (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) (vs : Args) :=
  if (field vs 2).all (· ≤ 1) then
    columnResult w env pending loc lines xs (field vs 0) (field vs 1) (field vs 2)
  else failure w env pending loc

theorem locate (h : Ending w env shadow r loc lines last xs textpc%L.locateCommand s m)
    (buf : Loaded s vs) (enough : 1400215 ≤ gas) :
    Matches (Related P) (locateResult w env pending loc lines xs vs)
      (Console.cycle .terminal gas (.running none m)) := by
  have values : Coordinates s (field vs 0) (field vs 1) (field vs 2) :=
    ⟨buf.small 0,buf.small 1,buf.small 2,buf.first,buf.second,buf.third⟩
  clear buf
  rw [locateResult]
  generalize field vs 2 = shape at values ⊢
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,next,run⟩ := h.optional values.visSmall values.visValue (textstep%L.locateCommand _)
    (fun t => textstep%L.locateCommand_4 t) k
  rw [run]
  have fr : Frame s (compared s .X7 256) [] := Frame.refl.cmp
  cases shape with
  | none => exact checkColumn next (values.keep fr) (by omega)
  | some i =>
    have small : i ≤ 256 := values.visSmall.le
    have value : (compared s .X7 256).get .X7 = .ofNat 64 i := values.visValue
    rw [ite_eq_right (by simp)] at next
    obtain ⟨g,rfl⟩ := splitGas k 2
    obtain ⟨b,last,step⟩ := next.maximum small value (j:=1) (by decide)
      (textstep%L.locateCommand_8 _) rfl (fun x => textstep%L.locateCommand_12 x) g
    rw [step]
    by_cases large : 1 < i
    · rw [ite_eq_left large] at last
      rw [ite_eq_right (by simp;omega)]
      exact last.illegal (by omega)
    · rw [ite_eq_right large] at last
      rw [ite_eq_left (by simp;omega)]
      exact checkColumn last (values.keep fr.cmp) (by omega)

end GWBasic.Proofs.Text.Terminal
