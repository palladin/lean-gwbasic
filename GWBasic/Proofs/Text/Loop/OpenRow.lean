import GWBasic.Proofs.Text.Loop.Depth
import GWBasic.Proofs.Text.Loop.Unmatched
import GWBasic.Proofs.Text.Control.EndLine
import GWBasic.Proofs.Text.Expression.Skip

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Live SourceAt Tokens)
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas)
open Entry.Flow (packed head size)
open Statement (Cursor Fragment)
open Expression (Input Path extendStep)
open Control.Reference (keep)
open Record (unpack)
open Spec (Code Token spaces NumericType Header scanNext findNext)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState XReg)
open Entry.Flow.Loop (At)
open Control.Stack (siteOf)
open Screen (Aligned)
open Entry.Flow.Loop.Search (flag)
open Entry.Store.Extended (tag_ok)

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {pc dst : Int64} {r : Fragment}
  {xs ys : Code} {i : Fin 26} {kind : NumericType} {b : UInt8} {P : Invariant} {p : Spec.Cursor}
  {hdr : Header} {pending : Spec.Pending} {x : Token} {list : Bool} {depth : Nat}

/-! Every search transition consumes a token or lands at the counter of the matching NEXT. -/

def Decision.tracks (n : Nat) (xs : Code) (out : Sum Nat Code) : Decision → Prop
  | .hit => out = .inr (unpack (spaces xs)) ∧ Aligned xs
  | .follow d l => out = scanNext.loop d l (unpack xs) ∧ InList l xs ∧ d ≤ n+1

theorem tracks (suf : List.IsSuffix (x::xs) r.encoded.body)
    (state : InList list (x::xs)) (n : Nat) :
    (choose n (visit x list)).tracks n xs (scanned n xs (visit x list)) := by
  cases eq : visit x list with
  | nest => exact ⟨rfl,nofun,Nat.le_refl _⟩
  | skip l => exact ⟨rfl,skipList state eq,Nat.le_succ _⟩
  | close =>
    have aligned := (closeList suf state eq).1
    cases n with
    | zero => exact ⟨rfl,aligned⟩
    | succ k => exact ⟨rfl,fun _ => .start aligned,by omega⟩

abbrev changes : List XReg := [.X5,.X6,.X30,.X4,.X27,.X1]

theorem decision (a : Tokens (x::xs)) (suf : List.IsSuffix (x::xs) r.encoded.body)
    (src : InList list (x::xs)) (cur : Cursor stop (packed (x::xs)) s)
    (val : s.get .X6 = .ofNat 64 depth) (small : depth ≤ 65536) (state : s.get .X5 = flag list) :
    ∃ d : Decision, ∃ t, Path 26 textpc%L.findNext s d.target t ∧
      Frame s t [.X5,.X6] ∧ d.regs t ∧ d.tracks depth xs (scanNext.loop depth list (unpack (x::xs))) ∧
      (d = .hit → (tokenBytes x).length = 1) := by
  obtain ⟨b,fb,first⟩ := classify a cur state
  obtain ⟨t,second,ft,regs⟩ :=
    decideStep ((fb.reg _ (by decide)).trans val) small ((fb.reg _ (by decide)).trans state) x
  rw [scanWord _ _ a]
  refine ⟨_,t,first.add second,(fb.weaken (by decide)).trans ft,regs,tracks suf src _,?_⟩
  intro hit
  apply (closeList suf src _).2
  cases eq : visit x list <;> rw [eq] at hit <;> first | rfl | contradiction

theorem callNext {bs : List UInt8}
    (cur : Cursor stop (b::bs) s)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.nextChar
      (s.put .X30 dst.toUInt64.toBitVec))) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t, Path (7+Entry.leading bs*5) pc s dst t ∧ Frame s t Control.Path.nextRegs ∧
      Cursor stop (Entry.afterSpaces bs) t := by
  let a := s.put .X30 dst.toUInt64.toBitVec
  have fr : Frame s a [.X30] := Frame.refl.put (by decide)
  obtain ⟨t,ft,next,run⟩ := Control.Path.nextChar (keep cur fr) 0
  rw [show CPU.returnPC a .X30 = dst by unfold CPU.returnPC a;rw [get_put,ite_eq_left rfl]] at run
  exact ⟨t,((Path.step bl plain).add (.ofZero run)).extend (by omega),
    (fr.weaken (by decide)).trans (ft.weaken (by decide)),next⟩

/-! Run one packed record. The scan budget charges each byte once, including the payload of each numeric token. -/

inductive RowResult (r : Fragment) (stop max : Nat) (s : CPU.State) : Sum Nat Code → Int64 → Prop
  | endOfLine {d : Nat} (cur : Cursor stop [] s) (val : s.get .X6 = .ofNat 64 d) (small : d ≤ max) :
      RowResult r stop max s (.inl d) textpc%L.scanLoopLine
  | found {ys : Code} (cur : Cursor stop (packed ys) s) (input : Input r ys) :
      RowResult r stop max s (.inr (unpack ys)) textpc%L.matchingNext_4

theorem scan {bound : Nat} (a : Tokens xs) (suf : List.IsSuffix xs r.encoded.body)
    (src : InList list xs) (cur : Cursor stop (packed xs) s)
    (val : s.get .X6 = .ofNat 64 depth) (state : s.get .X5 = flag list)
    (small : depth + size xs ≤ bound) (limit : bound ≤ 65536) :
    ∃ dst t, Path (2+40*size xs) textpc%L.findNext s dst t ∧
      Frame s t changes ∧ RowResult r stop bound t (scanNext.loop depth list (unpack xs)) dst := by
  induction xs generalizing s depth list with
  | nil =>
    have step := steps% L.findNext .. L.findNext_4 from s
    rw [ite_eq_left (by rw [compared_eq,beq_iff_eq];exact cur.head)] at step
    have fr : Frame s (compared s .X1 0) [] := Frame.refl.cmp
    have empty : scanNext.loop depth list (unpack []) = .inl depth := by cases depth <;> rfl
    rw [empty]
    exact ⟨_,_,step,fr.weaken (by decide),.endOfLine (cur.keep fr) val (by omega)⟩
  | cons x xs ih =>
    rw [Entry.Flow.size_cons] at small ⊢
    obtain ⟨d,t,path,fr,regs,next,len⟩ := decision a suf src cur val (by omega) state
    have look := keep cur fr
    have width := (tag_ok a.ok).2.1
    have pos : 0 < (tokenBytes x).length := by omega
    cases d with
    | hit =>
      obtain ⟨eq,align⟩ := next
      have one := len rfl
      obtain ⟨b,bs,bytes⟩ := List.exists_cons_of_ne_nil (show tokenBytes x ≠ [] from List.ne_nil_of_length_pos pos)
      rw [bytes,List.length_cons] at one
      have nil : bs = [] := List.length_eq_zero_iff.mp (by omega)
      subst bs
      rw [packed,List.flatMap_cons,bytes,List.singleton_append] at look
      obtain ⟨v,run,fv,after⟩ := callNext look (dst:=textpc%L.matchingNext_4) (textstep%L.matchingNext _)
      rw [a.tail.bytes] at after
      rw [eq]
      have lead : Entry.leading (packed xs) ≤ size xs := Entry.leading_le _
      exact ⟨_,_,(path.add run).extend (by change 26+(7+Entry.leading (packed xs)*5) ≤ _;omega),
        (fr.weaken (by decide)).trans (fv.weaken (by decide)),.found after (afterClose suf a align)⟩
    | follow n l =>
      obtain ⟨eq,track,le⟩ := next
      obtain ⟨v,step,fv,after⟩ := Control.Stack.skipToken a.ok look textpc%L.findNext
      have advance := (Path.step (textstep%L.scanLoop t)).add step
      obtain ⟨dst,z,run,fz,result⟩ := ih a.tail ((List.suffix_cons _ _).trans suf) track after
        ((fv.reg _ (by decide)).trans regs.1) ((fv.reg _ (by decide)).trans regs.2) (by omega)
      rw [eq]
      exact ⟨dst,z,((path.add advance).add run).extend (by omega),
        ((fr.weaken (by decide)).trans (fv.weaken (by decide))).trans fz,result⟩

/-! At the line terminator a stored search advances to the next physical record. A direct search has no following records. -/

section
open Control (Position)
open Entry.Store.Extended (records)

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

end

/-! Read the next stored line number, clear the NEXT-list flag and skip leading spaces. -/

open Entry.Store.Extended (record_length)
open Entry (read_put leading)
open Expression (PointerAt)

variable {pre : List Row} {line : Row}

theorem openRow (row : Control.RecordAt pre line s)
    (pos : s.get .X10 = .ofNat 64 (Control.address pre)) :
    ∃ t, Path 7 textpc%L.scanLoopLine_20 s textpc%L.scanLoopLine_48 t ∧
      Frame s t [.X12,.X4,.X27,.X0,.X5] ∧ t.get .X12 = .ofNat 64 line.number ∧
      t.get .X4 = .ofNat 64 (Control.address pre+1) ∧ t.get .X5 = flag false := by
  have fit := row.fits
  have small := row.small
  have buf := row.bytes
  rw [record,List.append_assoc,bytesAt.append] at buf
  rw [record_length] at fit
  have data : bytesAt s (Control.address pre) [line.number.toUInt8, (line.number >>> 8).toUInt8] := buf.1
  obtain ⟨lo,tail⟩ := bytesAt.cons.mp data
  have high := (bytesAt.cons.mp tail).1
  have next : BitVec.ofNat 64 (Control.address pre) + 1 = .ofNat 64 (Control.address pre + 1) := by
    rw [BitVec.ofNat_add (Control.address pre) 1];rfl
  have path := steps% L.scanLoopLine_20 .. L.scanLoopLine_44 from s
  refine ⟨_,path,?_,?_,?_,?_⟩
  · keep_registers
  all_goals simp only [get_put,read_put,ite_true,reduceCtorEq,ite_false,pos,
    small_mask (by omega : Control.address pre < 65536),lo,next,
    small_mask (by omega : Control.address pre + 1 < 65536),high,
    Entry.Store.header (by omega : line.number ≤ 65535)]
  rfl

theorem firstToken (row : Control.RecordAt pre line s)
    (ptr : s.get .X4 = .ofNat 64 (Control.address pre+1)) :
    ∃ t, Path (8+5*leading (packed line.encoded.body)) textpc%L.scanLoopLine_48 s textpc%L.findNext t ∧
      Frame s t Control.Path.nextRegs ∧ Cursor (Control.stop pre line) (packed (spaces line.encoded.body)) t := by
  let a := s.put .X30 (textpc%L.scanLoopLine_52).toUInt64.toBitVec
  let b := a.put .X4 (a.get .X4+1)
  have f : Frame s b Control.Path.nextRegs := (Frame.refl.put (by decide)).put (by decide)
  have fit := row.fits
  rw [record_length] at fit
  have data := row.bytes
  rw [record,List.append_assoc,bytesAt.append] at data
  have cur : PointerAt (Control.stop pre line) (packed line.encoded.body) b := by
    change PointerAt (Control.address pre+2+size line.encoded.body) _ _
    change Control.address pre + (3+size line.encoded.body) ≤ 61324 at fit
    refine ⟨by omega,Nat.le_add_left _ _,?_,?_⟩
    · rw [show (packed line.encoded.body).length = size line.encoded.body from rfl,Nat.add_sub_cancel]
      exact data.2.same f.mem
    rw [show (packed line.encoded.body).length = size line.encoded.body from rfl,Nat.add_sub_cancel]
    simp only [b,a,get_put,ite_true,reduceCtorEq,ite_false,ptr,BitVec.ofNat_add]
    simp [BitVec.add_assoc]
  obtain ⟨t,ft,look,path⟩ := cur.skip 0
  rw [show CPU.returnPC b .X30 = textpc%L.scanLoopLine_52 by simp [CPU.returnPC,b,a,get_put];rfl] at path
  rw [(Loop.row line).bytes] at look
  have start := (Path.step (textstep%L.scanLoopLine_48 s)).add (Path.step (textstep%Control.Path.L.nextChar a))
  have run := extendStep (start.add (.ofZero path)) (textstep%L.scanLoopLine_52 _)
  exact ⟨t,run.extend (by omega),f.trans (ft.weaken (by decide)),look⟩

end GWBasic.Proofs.Text.Loop
