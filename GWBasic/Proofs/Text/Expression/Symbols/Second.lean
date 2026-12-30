import GWBasic.Proofs.Text.Expression.Symbols.Close

/-! Save the first index, branch on the comma and evaluate a second index only if present. -/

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
variable {ctx : Context st dst ret}

open Temps (skipCost)
open Spec.Expression (indices closing)
variable {ptr : Nat} {done : Action.Done (List Nat × Code)}


verify_text L.indexedName .. L.indexedName_4
verify_text L.indexedName_12 .. L.indexedName_28
verify_text L.indexedName_36 .. L.indexedName_36

theorem second (repair : Correction P) (sub : Parse P fuel)
    (pending : Spec.Pending) (done : Action.Done (List Nat × Code))
    (used : Consumed zs xs) (bound : i ≤ 32767)
    (h : Top w env shadow r loc lines last target (ctx.stack ptr dim sym [i]) n xs textpc%L.indexedName_12 s m)
    (depth : 4*(args xs).length+2 ≤ fuel) (enough : budget st xs + 475006 ≤ gas)
    (cont : Result P w shadow r loc lines last ctx ptr dim sym zs pending done) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (comma w fuel i (args xs)) done)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨l,rfl⟩ := splitGas gas 3
  let t := compared (s.put .X7 1) .X1 44
  have fr : Frame s t [.X7] := (Frame.refl.put (by decide)).cmp
  have test : (!t.equal) = true ↔ head xs ≠ 44 := by
    have ch : s.get .X1 = CPU.widen (head xs) := h.cursor.head
    simp only [t,compared_eq,get_put,reduceCtorEq,ite_false,ch,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq]
    exact not_congr (show CPU.widen (head xs) = CPU.widen 44 ↔ head xs = 44 from Entry.Scan.byte_eq)
  have path : Path 3 textpc%L.indexedName_12 s
      (if !t.equal then textpc%L.nameClosing else textpc%L.indexedName_24) t :=
    steps% L.indexedName_12 .. L.indexedName_20 from s
  obtain ⟨g,b,le,hb,kb,eb⟩ := h.machine.walk path l
  have top := h.move fr hb kb
  rw [eb]
  by_cases ok : head xs = 44
  case neg =>
    rw [ite_eq_left (test.mpr ok)] at top
    have no : ¬∃ ts, args xs = .char ',' :: ts := mt (h.input.toTail.toTokens.begins 44).mpr ok
    rw [one no]
    exact finish repair pending done (by simp) (by simp [Indices,bound]) used top
      (by simp [t,get_compared,get_put]) (by omega) cont
  rw [ite_eq_right (mt test.mp (not_not_intro ok))] at top
  obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ',' :: ts := Control.Path.symbol h.input.toTail.toTokens ok
  obtain ⟨input,sep,start⟩ := h.input.punct (by decide)
  have pay := Calls.price st h.input sep
  have shorter := sep.shorter
  obtain ⟨q,rfl⟩ := splitGas g (skipCost ts)
  obtain ⟨a,d,_,_,ready,step⟩ := Calls.advance top (by decide)
    (next:=textpc%L.indexedName_28) (textstep%L.indexedName_24 _) q
  rw [step,start,two h.input.toTail.toTokens.tail input]
  apply Calls.indexArgument repair sub pending _ ready (Calls.room h.room sep)
    (next:=textpc%L.indexedName_32) (textstep%L.indexedName_28 _)
    (by have := h.depth;omega) (by omega) (by rw [ctx.credit];omega)
  intro env' ys n' s' m' j g' consumed parsed value small left
  rw [ctx.credit] at left
  obtain ⟨k,rfl⟩ := splitGas g' 2
  obtain ⟨z,hz,ez⟩ := secondIndex parsed value (k+1)
  obtain ⟨u,hu,ku,eu⟩ := hz.machine.step (textstep%L.indexedName_36 _) k
  have last' := hz.move (Frame.refl.put (rs:=[.X7]) (by decide)) hu ku
  rw [ez,eu]
  exact finish repair pending done (by simp) (by simp [Indices,bound,small]) ((used.trans sep).trans consumed)
    last' (by rw [get_put,ite_eq_left rfl];rfl) (by omega) cont

end GWBasic.Proofs.Text.Expression.Symbols
