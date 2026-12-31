import GWBasic.Proofs.Text.Loop.OpenRow
import GWBasic.Proofs.Interactive.Loop.Locate

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active SourceAt Tokens)
open Entry (Frame get_put get_compared compared compared_eq compared_ge splitGas)
open Entry.Flow (packed head size)
open Entry.Flow.Stack (base)
open Statement (Cursor Fragment)
open Control.Reference (keep)
open Control.Path (reach)
open Record (unpack)
open Spec (Code spaces NumericType Header)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState XReg)
open Entry.Flow.Loop (room)
open Control.Stack (siteOf)
open Expression (Path)

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {pc dst : Int64} {r : Fragment}
  {xs ys : Code} {i : Fin 26} {kind : NumericType} {b : UInt8} {P : Invariant}
  {p exit : Spec.Cursor} {hdr : Header} {pending : Spec.Pending}

/-! The end address X11 bounds record traversal. Preserve X6 and the incomplete frame across a line change. -/

section
open Spec (findNext)
open Entry.Flow.Loop.Search (flag)
open Control (Position)
open Entry.Store.Extended (records record_length)
open Entry (leading)

variable {pre post : List Row} {line : Row}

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

end

/-! Induct over the remaining physical records. Each boundary preserves the search depth and consumes a bounded number of instructions. -/

section
open Spec (scanNext findNext)
open Entry.Flow.Loop.Search (flag scanSpaces scanSeparators)
open Entry.Store.Extended (records record_length)

variable {list : Bool} {depth : Nat} {pre post : List Row} {line : Row}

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

end

/-! A frame write leaves the active statement intact, even if the command lives in the direct input buffer. -/

open Control.Stack (Kept origin)
open Statement (Rest)

theorem preserveSource (k : Kept n s t) (src : SourceAt w shadow r s loc lines stop)
    (whereAt : Control.Origin w shadow t loc lines)
    (base : loc ≠ none → t.get .X10 = s.get .X10) :
    SourceAt w shadow r t loc lines stop := by
  cases src with
  | direct buf =>
    have := Statement.code_bound r.origin
    exact .direct (k.frames buf (.inr ⟨Nat.le_refl _,by simp;omega⟩))
  | stored pos b _ _ =>
    have mode := origin whereAt
    exact .stored pos ((base (by simp)).trans b) mode.1 (mode.2 _ rfl)

theorem preserveCursor (k : Kept n s t) (h : Active w env shadow loc lines pc s m)
    (src : SourceAt w shadow r s loc lines stop)
    (suf : List.IsSuffix xs r.encoded.body) (cur : Cursor stop (packed xs) s)
    (ptr : t.get .X4 = s.get .X4) (look : t.get .X1 = s.get .X1) :
    Cursor stop (packed xs) t := by
  obtain ⟨_,site,_⟩ := siteOf src
  have lo := (Control.Stack.buffer (env:=env) h.toLive site suf).1
  have hi : stop < 63240 := by
    cases src with
    | direct buf => have := Statement.code_bound r.origin;unfold Fragment.stop;omega
    | stored pos _ _ _ =>
      have fit := (h.toLive.recordAt pos).fits
      rw [Entry.Store.Extended.record_length] at fit
      unfold Control.stop;omega
  refine ⟨cur.fits,cur.size,k.work cur.data (.inr (.inr ⟨lo,?_⟩)),
    ptr.trans cur.ptr,look.trans cur.head⟩
  have := cur.size
  rw [List.length_append,List.length_singleton]
  omega

verify_text L.saveStride_56 .. L.saveStride_68

theorem searchStart (a : HeaderAt w shadow env p hdr s i kind)
    (h : Searching w env shadow p.line p.following textpc%L.saveStride_60 s m)
    (src : SourceAt w shadow r s p.line p.following stop)
    (rest : Rest r xs p.body) (cur : Cursor stop (packed xs) s)
    (pending : Spec.Pending) (enough : 6400003 ≤ gas) :
    Matches (Related P) (lift env (Spec.enterLoop .terminal (env.state w pending) p hdr Spec.Session.invalidCounter))
      (Console.cycle .terminal gas (.running none m)) := by
  have path := steps% L.saveStride_60 .. L.saveStride_68 from s
  have fr : Frame s ((s.put .X6 0).put .X5 0) [.X6,.X5] := by keep_registers
  obtain ⟨k,le,run⟩ := path
  obtain ⟨g,rfl⟩ := splitGas gas (0+k)
  obtain ⟨u,last,eq⟩ := h.reach fr (run 0) g
  rw [eq]
  exact findNextCorrect (a.keep fr) last (src.keep fr) rest (keep cur fr)
    (by simp [get_put]) (by simp [get_put]) pending (by omega)

end GWBasic.Proofs.Text.Loop
