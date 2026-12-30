import GWBasic.Proofs.Text.Loop.NextRow
import GWBasic.Proofs.Interactive.Loop.Locate

/-! Induct over the remaining physical records. Each boundary preserves the search depth and consumes a bounded number of instructions. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active Live SourceAt Tokens)
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas)
open Entry.Flow (packed head size)
open Entry.Flow renaming address → positionOf
open Entry.Flow.Stack (base count tagOf Parameters word)
open Entry.Store.Extended (CodeOK)
open Statement (Cursor Fragment delimiter)
open Expression (Input)
open Control.Reference (keep)
open Control.Path (exec more reach)
open Record (unpack)
open Spec (Code Token spaces Value NumericType Counter)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState XReg)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {pc dst : Int64}
  {r : Fragment} {xs ys zs : Code} {i : Fin 26} {kind : NumericType} {b : UInt8}
  {fs : List Spec.Frame} {c : Counter} {P : Invariant}
open Entry (Writes)
open Entry.Flow.Loop (Data At arguments room span markRegs)
open Entry.Flow.Loop renaming counter → makeCounter
open Control.Stack (siteOf)
open Spec (Header)
open Expression (Path extendStep)
variable {p exit : Spec.Cursor} {hdr : Header} {rs : List XReg} {pending : Spec.Pending}
open Control.Stack (Loose Plain alignedShape)
open Screen (Aligned)
open Spec (scanNext findNext)
open Entry.Flow (space_free)
variable {x : Token} {list : Bool} {depth : Nat}
open Entry.Flow.Loop.Search (stopList flag)
open Entry.Store.Extended (tag tag_ok)
open Control (Position)
open Entry.Store.Extended (records record_length)
variable {pre post : List Row} {line : Row}
open Entry (read_put leading)
open Expression (PointerAt)
open Entry.Flow.Loop.Search (scanSpaces scanSeparators)


def locatedExit (env : Runtime) (w : Spec.Workspace) (pending : Spec.Pending)
    (p : Spec.Cursor) (hdr : Header) : Option Spec.Cursor → Spec.Session.Transition
  | none => lift env (Spec.report .terminal (env.state w pending) p.line .forWithoutNext)
  | some exit => checkExit env w pending p exit hdr

private theorem searchStep (depth : Nat) (loc : Option Nat) (xs : Code) (lines : List Spec.Line) :
    findNext.search depth loc xs lines =
      match scanNext depth xs with
      | .inr args => some ⟨loc,args,lines⟩
      | .inl n => match lines with
        | [] => none
        | l::rest => findNext.search n (some l.number) l.body rest := by
  cases lines <;> rw [findNext.search] <;> rfl

theorem findRows (post : List Row) (a : HeaderAt w shadow env p hdr s i kind)
    (h : Searching w env shadow loc (post.map Row.source) textpc%L.findNext s m)
    (after : Following w shadow loc stop post)
    (src : SourceAt w shadow r s loc (post.map Row.source) stop)
    (ok : Tokens xs) (suf : List.IsSuffix xs r.encoded.body) (cur : Cursor stop (packed xs) s)
    (val : s.get .X6 = .ofNat 64 depth) (state : s.get .X5 = flag false)
    (eq : scanNext depth ys = scanNext depth (unpack xs))
    (fit : depth + remaining xs post ≤ 65536) (pending : Spec.Pending)
    (enough : cost env.stack + 87030 + 40*remaining xs post ≤ gas) :
    Matches (Related P) (locatedExit env w pending p hdr (findNext.search depth loc ys (post.map Row.source)))
      (Console.cycle .terminal gas (.running none m)) := by
  induction post generalizing r s m stop depth xs ys loc gas with
  | nil | cons line post ih =>
    unfold remaining at fit enough
    obtain ⟨dst,t,⟨k,le,path⟩,fr,result⟩ :=
      scan ok suf (list:=false) nofun cur val state (Nat.le_refl _) (by omega)
    obtain ⟨g,rfl⟩ := splitGas gas (0+k)
    obtain ⟨u,last,run⟩ := h.reach fr (path 0) g
    rw [run,searchStep,eq,scanNext]
    generalize res : scanNext.loop depth false (unpack xs) = z at result ⊢
    cases result
    case found look input =>
      exact markExit (a.keep fr) last (src.keep fr) input look pending (by omega)
    rename_i d look num lo
    try exact missing (a.keep fr) last after look pending (by unfold cost at enough;omega)
    all_goals
      have len := (Loop.row line).length
      have bytes : (records ((line::post).map Row.encoded)).length =
          3 + size line.encoded.body + (records (post.map Row.encoded)).length := by
        rw [List.map_cons,records,List.flatMap_cons,List.length_append,record_length]
      rw [bytes] at fit enough
      obtain ⟨j,pre,v,y,low,fv,active,site,next,zero,ct,same⟩ :=
        nextRow last after look (gas:=g) (by omega)
      rw [same]
      refine ih ((a.keep fr).keep fv) active next site (Loop.row line).rest
        (List.dropWhile_suffix _) ct ((fv.reg _ (by decide)).trans num) zero ?_
        (by unfold remaining;omega) (by unfold remaining;omega)
      rw [←(Loop.row line).source,Record.row,scanSpaces]


theorem findNextCorrect (a : HeaderAt w shadow env p hdr s i kind)
    (h : Searching w env shadow p.line p.following textpc%L.findNext s m)
    (src : SourceAt w shadow r s p.line p.following stop)
    (rest : Statement.Rest r xs p.body) (cur : Cursor stop (packed xs) s)
    (zero : s.get .X6 = 0) (clear : s.get .X5 = 0)
    (pending : Spec.Pending) (enough : 6400000 ≤ gas) :
    Matches (Related P) (lift env (Spec.enterLoop .terminal (env.state w pending) p hdr Spec.Session.invalidCounter))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨post,eq,after,range⟩ := following (env:=env) h.toLive src rest.suffix
  have tokens := (Loop.row r.origin).sub (rest.suffix.trans r.suffix).subset
  have scan : scanNext 0 p.body = scanNext 0 (unpack xs) := by
    rw [←rest.inverse,←Statement.skip_source tokens.ok,scanSeparators]
  have budget : cost env.stack + 87030 + 40*remaining xs post ≤ gas := by
    have := a.room
    unfold Spec.frameLimit at this
    unfold cost
    omega
  rw [eq] at h src
  have answer := findRows (P:=P) (depth:=0) post a h after src tokens rest.suffix cur zero clear scan (by omega) pending budget
  rw [←eq,←show findNext p = findNext.search 0 p.line p.body p.following from rfl] at answer
  rw [Spec.enterLoop]
  cases result : findNext p with
  | none => rw [result] at answer;exact answer
  | some exit =>
    rw [result,locatedExit,checkExit,Entry.Flow.Loop.mismatch] at answer
    dsimp only
    split
    · rename_i bad
      rw [ite_eq_left bad] at answer
      exact answer
    rename_i valid
    rw [ite_eq_right valid] at answer
    split
    · rename_i wrong
      rw [ite_eq_left wrong] at answer
      exact answer
    rename_i same
    rw [ite_eq_right same] at answer
    exact answer

end GWBasic.Proofs.Text.Loop
