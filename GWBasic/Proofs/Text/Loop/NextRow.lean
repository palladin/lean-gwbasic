import GWBasic.Proofs.Text.Loop.OpenRow

/-! The end address X11 bounds record traversal. Preserve X6 and the incomplete frame across a line change. -/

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


abbrev rowRegs : List XReg := [.X10,.X12,.X4,.X27,.X0,.X5,.X1,.X30]

theorem advanceRow (h : Searching w env shadow loc lines textpc%L.scanLoopLine s m)
    (after : Following w shadow loc stop (line::post)) (cur : Cursor stop [] s) :
    ∃ t pre, Path 5 textpc%L.scanLoopLine s textpc%L.scanLoopLine_20 t ∧
      Frame s t [.X10] ∧ Position w shadow pre (line::post) ∧
      t.get .X10 = .ofNat 64 (Control.address pre) ∧ t.get .X24 = 1 := by
  cases h.origin with
  | direct => cases after
  | stored _ _ mode _ =>
    obtain ⟨pre,pos,addr⟩ := after
    obtain ⟨limit,fits,_⟩ := h.toLive.suffix pos
    have le : Control.address pre < Control.address pre + (records ((line::post).map Row.encoded)).length := by
      rw [List.map_cons,Entry.Store.Extended.records,List.flatMap_cons,List.length_append,record_length]
      omega
    have idx : s.get .X4 + 1 = .ofNat 64 (Control.address pre) := by
      rw [addr,show s.get .X4 = .ofNat 64 stop from cur.ptr,BitVec.ofNat_add stop 1];rfl
    have first := steps% L.scanLoopLine .. L.scanLoopLine_4 from s
    rw [ite_eq_right (by simp [compared_eq,mode])] at first
    have path := first.add (steps% L.scanLoopLine_8 .. L.scanLoopLine_16 from (compared s .X24 0))
    rw [ite_eq_right (by
      simp only [compared_ge,get_put,get_compared,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,
        idx,limit,decide_eq_true_eq]
      rw [Entry.Store.ofNat_ge (by omega) (by omega)];omega)] at path
    refine ⟨_,pre,path,?_,pos,?_,?_⟩
    · keep_registers
    · simp [get_put,get_compared];exact idx
    simp [get_put,get_compared,mode]

theorem nextRow (h : Searching w env shadow loc lines textpc%L.scanLoopLine s m)
    (after : Following w shadow loc stop (line::post)) (cur : Cursor stop [] s)
    (enough : 20+5*leading (packed line.encoded.body) ≤ gas) :
    ∃ g pre t u, gas ≤ g+20+5*leading (packed line.encoded.body) ∧ Frame s t rowRegs ∧
      Searching w env shadow (some line.number) (post.map Row.source) textpc%L.findNext t u ∧
      SourceAt w shadow (.whole line) t (some line.number) (post.map Row.source) (Control.stop pre line) ∧
      Following w shadow (some line.number) (Control.stop pre line) post ∧ t.get .X5 = flag false ∧
      Cursor (Control.stop pre line) (packed (spaces line.encoded.body)) t ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,pre,first,fa,pos,idx,mode⟩ := advanceRow h after cur
  have info := h.toLive.recordAt pos
  obtain ⟨b,step,fb,num,ptr,clear⟩ := openRow {info with bytes:=info.bytes.same fa.mem} idx
  obtain ⟨t,path,ft,next⟩ := firstToken {info with bytes:=info.bytes.same (fb.mem.trans fa.mem)} ptr
  have fr : Frame s t rowRegs :=
    ((fa.weaken (by decide)).trans (fb.weaken (by decide))).trans (ft.weaken (by decide))
  obtain ⟨k,le,run⟩ := (first.add step).add path
  obtain ⟨g,rfl⟩ := splitGas gas (0+k)
  obtain ⟨u,rep,upper,eq⟩ := Block.silent h.here.rep (run 0) g
  have base := (ft.reg .X10 (by decide)).trans ((fb.reg _ (by decide)).trans idx)
  have stored := (ft.reg .X24 (by decide)).trans ((fb.reg _ (by decide)).trans mode)
  have number := (ft.reg .X12 (by decide)).trans num
  exact ⟨g,pre,t,u,by omega,fr,⟨h.toLive.move fr rep upper,.stored pos base stored number,
    (fr.reg _ (by decide)).trans h.column,h.frames.same fr.mem⟩,.stored pos base stored number,
    ⟨_,pos.shift,Control.next_record _ _⟩,(ft.reg _ (by decide)).trans clear,next,eq⟩

end GWBasic.Proofs.Text.Loop
