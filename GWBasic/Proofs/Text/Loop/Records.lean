import GWBasic.Proofs.Text.Loop.Scan
import GWBasic.Proofs.Text.Loop.Unmatched
import GWBasic.Proofs.Text.Control.EndLine

/-! At the line terminator a stored search advances to the next physical record. A direct search has no following records. -/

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


verify_text L.scanLoopLine .. L.scanLoopLine_52

def Following (w shadow : Spec.Workspace) (loc : Option Nat) (stop : Nat) (post : List Row) :=
  match loc with
  | none => post = []
  | some _ => ∃ pre, Position w shadow pre post ∧ Control.address pre = stop+1

def remaining (xs : Code) (post : List Row) := size xs + (records (post.map Row.encoded)).length

theorem following (h : Live w env shadow pc s m) (src : SourceAt w shadow r s loc lines stop)
    (suf : List.IsSuffix xs r.encoded.body) :
    ∃ post, lines = post.map Row.source ∧ Following w shadow loc stop post ∧ remaining xs post ≤ 60300 := by
  obtain ⟨_,site,_⟩ := siteOf src
  have bound := (Control.Stack.buffer (env:=env) h site suf).1
  change 1024 ≤ stop - size xs at bound
  cases src with
  | direct =>
    have len := Entry.Flow.size_le (suf.trans r.suffix)
    have max := Statement.code_bound r.origin
    change size r.origin.encoded.body ≤ 1275 at max
    exact ⟨[],rfl,rfl,by change size xs + 0 ≤ _;omega⟩
  | @stored pre post pos _ _ _ =>
    have addr := Control.next_record pre r.origin
    refine ⟨post,rfl,⟨_,pos.shift,addr⟩,?_⟩
    have fit := (h.suffix pos.shift).2.1
    unfold remaining
    omega

theorem endOfRow (h : Searching w env shadow loc lines textpc%L.scanLoopLine s m)
    (after : Following w shadow loc stop []) (cur : Cursor stop [] s) :
    ∃ t, Path 5 textpc%L.scanLoopLine s textpc%L.unmatchedFor t ∧ Frame s t [.X10] := by
  have first := steps% L.scanLoopLine .. L.scanLoopLine_4 from s
  cases h.origin with
  | direct mode =>
    rw [ite_eq_left (by simp [compared_eq,mode])] at first
    exact ⟨_,first.extend (by decide),Frame.refl.cmp⟩
  | stored _ _ mode _ =>
    obtain ⟨pre,pos,addr⟩ := after
    have bound := (h.toLive.suffix pos).1
    change s.get .X11 = .ofNat 64 (Control.address pre + 0) at bound
    rw [Nat.add_zero,addr] at bound
    have idx : s.get .X4 = .ofNat 64 stop := cur.ptr
    rw [ite_eq_right (by simp [compared_eq,mode])] at first
    have path := first.add (steps% L.scanLoopLine_8 .. L.scanLoopLine_16 from (compared s .X24 0))
    rw [ite_eq_left (by simp [compared_ge,get_compared,get_put,idx,bound,BitVec.ofNat_add])] at path
    refine ⟨_,path,?_⟩
    keep_registers

theorem missing (a : HeaderAt w shadow env p hdr s i kind)
    (h : Searching w env shadow loc lines textpc%L.scanLoopLine s m)
    (after : Following w shadow loc stop []) (cur : Cursor stop [] s)
    (pending : Spec.Pending) (enough : 247 ≤ gas) :
    Matches (Related P) (lift env (Spec.report .terminal (env.state w pending) p.line .forWithoutNext))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨t,⟨k,le,path⟩,fr⟩ := endOfRow h after cur
  obtain ⟨g,rfl⟩ := splitGas gas (0+k)
  obtain ⟨u,rep,upper,eq⟩ := Block.silent h.here.rep (path 0) g
  rw [eq]
  exact unmatched (a.keep fr) (h.toLive.move fr rep upper) ((fr.reg _ (by decide)).trans h.column)
    (h.frames.same fr.mem) pending (by omega)

end GWBasic.Proofs.Text.Loop
