import GWBasic.Proofs.Text.Expression.Symbols.Heap.Head

/-! Re-establish the complete expression invariant in the environment with the new binding. -/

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

namespace Heap

open Spec (Binding)
open Variables (contains occupied entries entry chars view)
open ImageIndex (opcode codeSize)
variable {row : Binding} {older rows : List Binding} {x y : Word} {ptr off : Nat}

variable {ctx : Context st dst ret}

variable {dims : List Nat} {ans : Option Nat}

open Spec.Action (resolve allocate)
variable {done : Action.Done (Binding × Nat)}

open Interactive.Entry (Writes get_write byte_widen)


theorem rebuild (mem : st.Live n s d) (room : st.room xs)
    (fr : Patch s t p (ceiling env)) (high : Published d e p) : st.Live n t e := by
  have bound := Stack.limit room
  refine ⟨fr.keep mem.bytes (by omega) (.inr (by unfold ceiling;omega)),
    (fr.reg _ (by decide)).trans mem.top,mem.floor,?_,high.native mem.native⟩
  intro i str present
  obtain ⟨lt,slot⟩ := mem.saved i str present
  exact ⟨lt,high.string slot⟩

theorem recover (h : Top w env shadow r loc lines last target st n xs pc s m)
    (after : At n resolved t u) (ok : space w env sym ix) (id : Label r last ptr sym)
    (missing : env.lookup sym (!ix.isEmpty) = none)
    (lim : Indices ix) (fr : Patch s t (start (fresh sym ix) env.bindings) (ceiling env))
    (high : Published m.data u.data (start (fresh sym ix) env.bindings))
    (built : Built t (start (fresh sym ix) env.bindings) sym ix env.bindings) :
    Top w (insert env sym ix) shadow r loc lines last target st n xs resolved t u := by
  have lo := (below ok).1
  have min : 1024 ≤ start (fresh sym ix) env.bindings := by unfold floor at lo;omega
  have hi : ceiling env ≤ 61324 := Nat.sub_le ..
  have old := h.active
  have vars := old.saved.variables
  have store : Variables (insert env sym ix) t u.data :=
    ⟨high.head,(high.memory _ _ (by decide) (by decide) (by decide)).trans vars.segment,
      fun i => (fr.read _ (by omega) (.inl (by omega))).trans (vars.types i),
      installed ok id lim fr built vars.bindings,vars.segmentBound,
      Variables.Unique.add (env:=env) (b:=fresh sym ix) vars.unique (by simpa [fresh] using missing)⟩
  have pers := old.saved.persistent.keep high.stable ⟨_,after.area.count⟩
  have saved : Text.Saved w (insert env sym ix) shadow t u :=
    ⟨old.saved.table,old.saved.cells,fits ok,
      ⟨pers.scratch,pers.mapped,pers.guest,pers.width,pers.bar⟩,store⟩
  have live : Live w (insert env sym ix) shadow resolved t u st.sp :=
    ⟨saved,fr.stored lo old.toLive,(fr.reg _ (by decide)).trans old.limit,
      after.rep,after.area.base,high.stack.trans old.here.stack,
      (high.memory _ _ (by decide) (by decide) (by decide)).trans old.here.slot,
      fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  have active : Active w (insert env sym ix) shadow loc lines resolved t u st.sp :=
    ⟨live,old.origin.keep (fr.reg _ (by decide)) (fr.reg _ (by decide)) (fr.reg _ (by decide)),
      (fr.reg _ (by decide)).trans old.column,old.frames.preserve
        (fun buf region => fr.keep buf (by omega) (by omega))⟩
  refine ⟨h.ok,h.input,fr.source hi h.source,active,fr.cursor lo hi h.source old.toLive h.input h.cursor,
    after.area.count,h.capacity,rebuild h.stack h.room fr high,h.room,
    by rw [CPU.returnPC,fr.reg _ (by decide)];exact h.link,h.depth,?_⟩
  refine ⟨fun x eq => (fr.reg _ (by decide)).trans (h.saved.reg x eq),?_⟩
  intro b a eq
  obtain ⟨prev,mem⟩ := h.saved.history b a eq
  exact ⟨.add (fresh sym ix) prev (by simpa [fresh] using missing),
    mem.trans (fun p k lo up => high.memory p k (by omega) (by omega) (.inr (by omega)))
      ⟨fun buf _ fits => fr.keep buf (by omega) (.inl (by omega))⟩⟩

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
