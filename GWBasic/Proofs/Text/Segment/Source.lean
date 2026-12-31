import GWBasic.Proofs.Text.Evaluation.Atom
import GWBasic.Proofs.Text.Control.Completion
import GWBasic.Proofs.Text.Evaluation.End

namespace GWBasic.Proofs.Text.Segment

open Evaluation
open Expression
open Core AArch64 Interactive
open Control (Active)
open Kraken.AArch64 (MachineData MachineState)
open Interactive.Entry.Flow (head)
open Statement (Fragment)
open Spec (Code Token spaces)
open Spec.Session (perform lift)
open Control.Reference (keep)
open Screen (mark)
open ImageIndex (opcode)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs ys : Code} {n : Nat} {c : Char} {pending : Spec.Pending} {b : UInt8}
  {raw : Code} {seg : Option Nat}

/-! DEF SEG stores zero for the default segment and segment plus one for an explicit assignment. -/

def site (seg : Option Nat) : Int64 := if seg.isSome then textpc%L.readSegment_16 else textpc%L.defCommand_24
def next (seg : Option Nat) : Int64 := if seg.isSome then textpc%L.readSegment_20 else textpc%L.defCommand_28
abbrev value (seg : Option Nat) : Word := .ofNat 64 (seg.elim 0 Nat.succ)
def write (d : MachineData) (seg : Option Nat) := High.write d 65976 (value seg)

theorem store (base : d.regs.X26 = 65536) (slot : Zero.Mapped d 65976)
    (arg : seg.isSome → CPU.val d .X17 = value seg) :
    Machine.cpu ImageIndex.code.labels ⟨d,site seg⟩ (opcode (site seg)) =
      .ok ⟨write d seg,next seg⟩ := by
  cases seg with
  | none =>
    change Kraken.Effects.run 0 (d.store (.ofInt 64 ((d.regs.X26.toBitVec.take 64).signed + 440))
      (w:=.W64) (0 : Word) (fun u => .done ⟨u,textpc%L.defCommand_28⟩)) = _
    rw [base]
    exact High.store (value:=0) slot (fun u => .done ⟨u,textpc%L.defCommand_28⟩)
  | some i =>
    simp only [site,next,Option.isSome_some,ite_true]
    change Kraken.Effects.run 0 (d.store (.ofInt 64 ((d.regs.X26.toBitVec.take 64).signed + 440))
      (w:=.W64) ((CPU.val d .X17).take 64) (fun u => .done ⟨u,textpc%L.readSegment_20⟩)) = _
    rw [base,arg rfl]
    simp only [BitVec.take,BitVec.extractLsb'_eq_self]
    exact High.store (value:=value (some i)) slot (fun u => .done ⟨u,textpc%L.readSegment_20⟩)

theorem saved (h : Text.Saved w env shadow s m) (bound : seg.getD 4096 < 65536) :
    Text.Saved w {env with segment:=seg} shadow s ⟨write m.data seg,next seg⟩ := by
  have stable : Stable m.data (write m.data seg) := by
    intro x n range
    exact High.other _ _ _ (by decide) (by have := range.2.1;omega) (Or.symm range.2.2.2.2)
  have old := h.persistent.keep stable (by
    unfold Zero.Mapped write
    rw [High.other _ _ _ (by decide) (by decide) (by decide)]
    exact h.persistent.scratch)
  exact ⟨h.table,h.cells,h.fits,⟨old.scratch,old.mapped,old.guest,old.width,old.bar⟩,
    ⟨(High.other _ _ _ (by decide) (by decide) (by decide)).trans h.variables.head,
      High.read ..,h.variables.types,h.variables.bindings,bound,h.variables.unique⟩⟩

theorem update (h : Active w env shadow loc lines (site seg) s m)
    (arg : seg.isSome → s.get .X17 = value seg) (bound : seg.getD 4096 < 65536) (gas : Nat) :
    ∃ b, Active w {env with segment:=seg} shadow loc lines (next seg) s b ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  have rep := h.here.rep
  have data : CPU.DataRep s (write m.data seg) := High.data (rep.state.data.pc s.pc) _ (by decide) (by decide)
  have step := store (seg:=seg) h.here.base ⟨_,h.saved.variables.segment⟩
    (fun present => (rep.state.data.vars .X17).trans (arg present))
  have after := Zero.represents (dst:=next seg) rep data rfl (by cases seg <;> simp only [next,Option.isSome] <;> decide +kernel)
  refine ⟨_,⟨⟨saved h.saved bound,h.stored,h.limit,after,h.here.base,h.here.stack,?_,
    fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩,h.origin,h.column,h.frames⟩,?_⟩
  · exact (High.other _ _ _ (by decide) (by decide) (by decide)).trans h.here.slot
  exact Zero.internal gas rep step (by cases seg <;> simp only [site,Option.isSome] <;> decide +kernel) (by cases seg <;> simp only [site,Option.isSome] <;> exact nofun)

/-! Separate the marker test from the optional equals sign and value in DEF SEG. -/

def set (seg : Option Nat) (env : Spec.Environment) := {env with segment:=seg}

def assign (loc : Option Nat) (lines : List Spec.Line) (tail : Code) : Success :=
  fun env st pair => perform .terminal st loc env pair.1.integer
    (fun env st z => Evaluation.finish loc lines tail (set (some z.toInt16.toUInt16.toNat) env) st pair.2)

def argument (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (tail : Code) (xs : Code) :=
  match xs with
  | .char '=' :: raw => perform .terminal (env.state w pending) loc env
      (Spec.Expression.read w raw) (assign loc lines tail)
  | _ => Evaluation.finish loc lines tail (set none env) (env.state w pending) xs

def run (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) :=
  perform .terminal (env.state w pending) loc env (Spec.Session.setup "DEF" w (args xs))
    (resume loc lines (rest xs))

theorem reject (h : Input r xs) (bad : head xs ≠ 158) :
    run w env pending loc lines xs =
      lift env (Spec.report .terminal (env.state w pending) loc .syntaxError) := by
  have ne : (Spec.identifier (args xs)).1 ≠ "SEG" := by
    intro eq
    obtain ⟨ys,rfl⟩ := Screen.compressed (b:=158) h.aligned (name:="SEG") (by decide) (by decide) eq
    exact bad rfl
  rw [run,Spec.Session.setup]
  dsimp only
  generalize Spec.identifier (args xs) = pair at ne ⊢
  obtain ⟨name,tail⟩ := pair
  change name ≠ "SEG" at ne
  split
  · rename_i eq;exact (ne (Prod.mk.inj eq).1).elim
  · rfl

theorem accept (h : Input r (mark 158::xs)) :
    run w env pending loc lines (mark 158::xs) =
    argument w env pending loc lines (rest (spaces xs)) (args (spaces xs)) := by
  have tokens := h.toTail.toTokens
  have name : Spec.identifier (args (mark 158::xs)) = ("SEG",args xs) :=
    (marker_name tokens h.aligned (by decide)).1
  rw [run,Spec.Session.setup]
  dsimp only
  rw [name,trimmed tokens.tail,sameRest tokens.tail]
  split
  case h_2 => rename_i eq;exact False.elim (eq _ rfl)
  rename_i eq
  cases (Prod.mk.inj eq).2
  generalize spaces (args xs) = raw
  cases raw with
  | nil => rfl
  | cons t ts =>
    cases t with
    | char c =>
      by_cases eq : c='='
      · subst c
        simp only [argument,Action.bind,Action.pure,Action.modifyEnv]
        simp only [checkEnd]
        rfl
      · unfold argument
        split
        · rename_i h;exact (eq (Token.char.inj (List.cons.inj h).1)).elim
        · split
          · rename_i h;exact (eq (Token.char.inj (List.cons.inj h).1)).elim
          · rfl
    | _ => rfl

end GWBasic.Proofs.Text.Segment
