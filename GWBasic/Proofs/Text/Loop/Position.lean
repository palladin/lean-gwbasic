import GWBasic.Proofs.Text.Loop.Suffix
import GWBasic.Proofs.Text.Frames.Site
import GWBasic.Proofs.Interactive.Loop.Position

/-! A saved NEXT target is a byte address. Its source identity is the line number and the exact unconsumed suffix. -/

namespace GWBasic.Proofs.Text.Loop

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed head size head_cons)
open Entry.Store.Extended (CodeOK tag tag_ok)
open Record (unpack)
open Spec (Code Token)
variable {xs ys zs : Code} {x y : Token} {s : CPU.State} {i : Nat}
open Statement (Fragment code)
open Frames (Site)
open Control (Live)
open Entry.Flow renaming address → positionOf
variable {w shadow : Spec.Workspace} {env : Runtime} {m : Kraken.AArch64.MachineState}
  {loc origin : Option Nat} {lines rest : List Spec.Line} {r q : Fragment}
  {stop last j : Nat} {pc : Int64}

private theorem sameNumber {ls : List Spec.Line} {a b : Spec.Line}
    (sorted : Entry.Store.Extended.Ordered ls) (left : a ∈ ls) (right : b ∈ ls)
    (num : a.number = b.number) : a = b := by
  induction ls with
  | nil => contradiction
  | cons h t ih =>
    obtain ⟨less,tail⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp left with rfl | l <;> rcases List.mem_cons.mp right with rfl | r
    · rfl
    · exact False.elim ((Nat.ne_of_lt (less _ r)) num)
    · exact False.elim ((Nat.ne_of_lt (less _ l)) num.symm)
    exact ih tail l r

private theorem endOfLine (live : Live w env shadow pc s m)
    (a : Site w shadow r s loc lines stop i) (b : Site w shadow q s origin rest last j) :
    (stop = last ↔ loc = origin) ∧ (loc = origin → r.origin.encoded.body = q.origin.encoded.body) := by
  have high {u post p} {z : Fragment} (pos : Control.Position w shadow p (z.origin::post))
      (endAt : u = Control.address p + 2 + (code z.origin).length) : u < 61440 := by
    have fits := (live.recordAt pos).fits
    rw [Entry.Store.Extended.record_length] at fits
    change Control.address p + (3 + (code z.origin).length) ≤ 61324 at fits
    omega
  cases a with
  | direct buf =>
    cases b with
    | direct mem =>
      have eq := unique (row r.origin) (row q.origin) buf mem
      exact ⟨iff_of_true (by unfold Fragment.stop code;rw [eq]) rfl,fun _ => eq⟩
    | stored pos =>
      have := high (z:=q) pos rfl
      exact ⟨iff_of_false (by unfold Fragment.stop;omega) (by simp),nofun⟩
  | stored pos =>
    cases b with
    | direct buf =>
      have := high (z:=r) pos rfl
      exact ⟨iff_of_false (by unfold Fragment.stop;omega) (by simp),nofun⟩
    | stored other =>
      have order := live.saved.table.valid.order
      have idx := Entry.Flow.Loop.index order pos.split other.split
      rw [Entry.Store.record_length,Entry.Store.record_length] at idx
      refine ⟨?_,fun eq => congrArg Spec.Line.body (sameNumber order ?_ ?_ (Option.some.inj eq))⟩
      · rw [Option.some.injEq]
        change _ ↔ r.origin.encoded.number = q.origin.encoded.number
        rw [←idx]
        unfold Control.address code Entry.Store.body Entry.Store.Extended.start Entry.Store.start
        unfold Entry.Store.records Entry.Store.Extended.records
        omega
      · rw [pos.split];simp
      · rw [other.split];simp

theorem samePosition (live : Live w env shadow pc s m)
    (a : Site w shadow r s loc lines stop i) (b : Site w shadow q s origin rest last j)
    (left : List.IsSuffix xs r.encoded.body) (right : List.IsSuffix ys q.encoded.body) :
    positionOf stop xs = positionOf last ys ↔ loc = origin ∧ unpack xs = unpack ys := by
  obtain ⟨index,root⟩ := endOfLine (env:=env) live a b
  have x := left.trans r.suffix
  have y := right.trans q.suffix
  constructor
  · intro eq
    obtain ⟨low,_,buf⟩ := Control.Stack.buffer (env:=env) live a left
    obtain ⟨lo,_,mem⟩ := Control.Stack.buffer (env:=env) live b right
    unfold positionOf size at eq
    rw [eq] at buf
    have same := unique ((row r.origin).sub x.subset) ((row q.origin).sub y.subset) buf mem
    subst ys
    exact ⟨index.mp (by omega),rfl⟩
  rintro ⟨line,body⟩
  rw [←root line] at y
  rw [suffix (row r.origin).ok x y body,index.mpr line]

end GWBasic.Proofs.Text.Loop
