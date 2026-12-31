import GWBasic.Proofs.Text.Loop.Commit
import GWBasic.Proofs.Text.Conditional.Source
import GWBasic.Proofs.Interactive.Loop.Scan
import GWBasic.Proofs.Text.Frames.Loose
import GWBasic.Proofs.Text.Expression.Punctuation

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Live SourceAt Tokens)
open Entry (Frame compared compared_eq splitGas Writes)
open Entry.Flow (packed head size)
open Entry.Flow renaming address → positionOf
open Entry.Flow.Stack (base word)
open Statement (Cursor Fragment delimiter)
open Expression (Input Path)
open Control.Reference (keep)
open Control.Path (exec more reach)
open Record (unpack)
open Spec (Code Token spaces NumericType Counter Header)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState XReg)
open Entry.Flow.Loop (arguments room markRegs)
open Control.Stack (siteOf)

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {pc dst : Int64} {r : Fragment}
  {xs ys zs : Code} {i : Fin 26} {kind : NumericType} {b : UInt8} {c : Counter} {P : Invariant}
  {p exit : Spec.Cursor} {hdr : Header} {rs : List XReg} {pending : Spec.Pending}

/-! Check the spelling and numeric kind of an explicit NEXT counter before installing its frame. -/

section
open Entry.Flow.Loop (slotEq mismatch)
open Entry.Flow.Assignment (name)
open Defaults (alpha)
open Spec.Session (invalidCounter)

verify_text L.matchingNext_36 .. L.matchingNext_68

def checkExit (env : Runtime) (w : Spec.Workspace) (pending : Spec.Pending)
    (p exit : Spec.Cursor) (hdr : Header) :=
  if invalidCounter exit.body then lift env (Spec.report .terminal (env.state w pending) exit.line .syntaxError)
  else if mismatch exit.body hdr.name then lift env (Spec.report .terminal (env.state w pending) exit.line .nextWithoutFor)
  else launch env w pending p exit hdr

theorem compareName (a : HeaderAt w shadow env p hdr s i kind)
    (h : Searching w env shadow loc lines textpc%L.matchingNext_60 s m)
    (src : SourceAt w shadow r s loc lines stop) (input : Input r xs)
    (addr : bytesAt s (base env.stack.length+12) (word (positionOf stop xs)))
    (cur : Cursor stop (packed xs) s) (yes : alpha (head xs))
    (pending : Spec.Pending) (enough : cost env.stack + 87000 ≤ gas) :
    Matches (Related P) (checkExit env w pending p ⟨loc,unpack xs,lines⟩ hdr)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨n,t,ys,j,k,le,fr,next,parsed,reg,_,call⟩ :=
    Scalar.read input cur yes (dst:=textpc%L.matchingNext_64) (textstep%L.matchingNext_60 _)
  have f : Frame s (compared t .X19 (t.get .X2 <<< 0)) Scalar.regs := fr.cmp
  have cmp := steps% L.matchingNext_64 .. L.matchingNext_68 from t
  have test : name j k = hdr.name ↔ (compared t .X19 (t.get .X2 <<< 0)).equal = true := by
    have key : hdr.name = name i kind := (a.data.params p p).name
    rw [compared_eq,beq_iff_eq,reg,fr.reg _ (by decide),a.dest,BitVec.shiftLeft_zero,slotEq,key]
  have bound : size xs ≤ 1275 := Nat.le_trans (Entry.Flow.size_le (input.suffix.trans r.suffix))
    (Statement.code_bound r.origin)
  obtain ⟨q,lim,path⟩ := (Path.ofZero call).add cmp
  obtain ⟨g,rfl⟩ := splitGas gas (0+q)
  obtain ⟨u,last,eq⟩ := h.reach f (path 0) g
  rw [eq,checkExit,ite_eq_right (by rw [invalidCounter_iff input];simp [yes])]
  by_cases same : name j k = hdr.name
  · rw [ite_eq_right (by rw [test.mp same];decide)] at last
    rw [ite_eq_right (by simp [mismatch,parsed.raw,same])]
    refine beginLoop (a.keep f) last (src.keep f) input (addr.same f.mem) ?_ ?_
      (next.keep Frame.refl.cmp) pending (by omega)
    · intro x tail read
      rw [parsed.raw] at read
      cases read
      exact same
    · rw [arguments,parsed.raw]
      exact After.ofTail parsed.tail parsed.edge
  rw [ite_eq_left (by rw [Bool.eq_false_iff.mpr (mt test.mpr same)];rfl)] at last
  rw [ite_eq_left (by simp [mismatch,parsed.raw,same])]
  exact Control.Stack.nextWithoutFor.reportAt (d:=.nextWithoutFor) (env.state w pending)
    (.inl (by decide)) last.toLive last.location env.bound last.column (by unfold cost at enough;omega)

end

/-! An empty NEXT is valid. Other operands have to start a scalar reference, including at a nested NEXT list comma. -/

section
open Entry.Flow.Loop (mismatch)
open Defaults (alpha)

private def tests : List Entry.Test.Case :=
  [⟨.eq,0,textpc%L.initCounter⟩,⟨.eq,39,textpc%L.initCounter⟩,⟨.eq,58,textpc%L.initCounter⟩]

private theorem check : Entry.Test.Checks exec .X1 textpc%L.matchingNext_60 textpc%L.matchingNext_36 tests := by
  text_chain L.matchingNext_36 to L.matchingNext_60

private theorem emptyName (input : Input r xs) (done : delimiter (head xs)) :
    Spec.variable? (unpack xs) = none := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [head,packed,Statement.first_token,Statement.delimiter_tag input.ok] at done
    rcases done with rfl|rfl <;> rfl

theorem validate (a : HeaderAt w shadow env p hdr s i kind)
    (h : Searching w env shadow loc lines textpc%L.matchingNext_36 s m)
    (src : SourceAt w shadow r s loc lines stop) (input : Input r xs)
    (addr : bytesAt s (base env.stack.length+12) (word (positionOf stop xs)))
    (cur : Cursor stop (packed xs) s)
    (pending : Spec.Pending) (enough : cost env.stack + 87010 ≤ gas) :
    Matches (Related P) (checkExit env w pending p ⟨loc,unpack xs,lines⟩ hdr)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨t,fr,n,le,path⟩ := Path.test check s
  have branch : ∀ b : UInt8, Entry.Test.select textpc%L.matchingNext_60 (CPU.widen b) tests =
      if delimiter b then textpc%L.initCounter else textpc%L.matchingNext_60 := by decide +kernel
  rw [show s.get .X1 = CPU.widen (head xs) from cur.head,branch] at path
  change n ≤ 6 at le
  obtain ⟨g,rfl⟩ := splitGas gas (0+n)
  obtain ⟨u,last,eq⟩ := h.reach fr (path 0) g
  rw [eq]
  by_cases done : delimiter (head xs)
  · rw [ite_eq_left done] at last
    have empty := emptyName input done
    rw [checkExit,ite_eq_right (by rw [invalidCounter_iff input];simp [done]),
      ite_eq_right (by simp [mismatch,empty])]
    refine beginLoop (a.keep fr) last (src.keep fr) input (addr.same fr.mem) ?_ ?_ (cur.keep fr)
      pending (by omega)
    · intros x ts read;rw [empty] at read;cases read
    · rw [arguments,empty]
      exact After.ofTail input.toTail (.inl input.aligned)
  rw [ite_eq_right done] at last
  by_cases yes : alpha (head xs)
  · exact compareName (a.keep fr) last (src.keep fr) input (addr.same fr.mem)
      (cur.keep fr) yes pending (by omega)
  obtain ⟨v,f,k,limit,run⟩ := Scalar.reject (cur.keep fr) yes (dst:=textpc%L.matchingNext_64)
    (textstep%L.matchingNext_60 _)
  obtain ⟨j,rfl⟩ := splitGas g (0+k)
  obtain ⟨_,bad,step⟩ := last.reach f (run 0) j
  rw [step,checkExit,ite_eq_left ((invalidCounter_iff input).mpr ⟨done,yes⟩)]
  exact bad.syntaxError pending (by unfold cost at enough;omega)

end

/-! Store the address of the matching NEXT without changing the saved bounds or any enclosing call or loop. -/

theorem lowWrite {j : Nat} {bs : List UInt8}
    (live : Live w env shadow pc s m) (src : SourceAt w shadow r s loc lines stop)
    (suf : List.IsSuffix xs r.encoded.body) (cur : Cursor stop (packed xs) s)
    (wr : Writes s t j bs rs) (hi : j+bs.length ≤ 912)
    (recAddr : XReg.X10 ∉ rs := by decide) (mode : XReg.X24 ∉ rs := by decide)
    (number : XReg.X12 ∉ rs := by decide) (ptr : XReg.X4 ∉ rs := by decide)
    (look : XReg.X1 ∉ rs := by decide) :
    SourceAt w shadow r t loc lines stop ∧ Cursor stop (packed xs) t := by
  obtain ⟨_,site,_⟩ := siteOf src
  have lo := (Control.Stack.buffer (env:=env) live site suf).1
  refine ⟨?_,cur.fits,cur.size,wr.preserve (by omega) cur.data ?_ (.inr (by omega)),
    (wr.reg _ ptr).trans cur.ptr,(wr.reg _ look).trans cur.head⟩
  · cases src with
    | direct buf =>
      have := Statement.code_bound r.origin
      exact .direct (wr.preserve (by omega) buf (by simp;omega) (.inr (by omega)))
    | stored pos b m n =>
      exact .stored pos ((wr.reg _ recAddr).trans b) ((wr.reg _ mode).trans m) ((wr.reg _ number).trans n)
  have := cur.fits
  have := cur.size
  rw [List.length_append,List.length_singleton]
  omega

theorem markExit (a : HeaderAt w shadow env p hdr s i kind)
    (h : Searching w env shadow loc lines textpc%L.matchingNext_4 s m)
    (src : SourceAt w shadow r s loc lines stop) (input : Input r xs)
    (cur : Cursor stop (packed xs) s)
    (pending : Spec.Pending) (enough : cost env.stack + 87020 ≤ gas) :
    Matches (Related P) (checkExit env w pending p ⟨loc,unpack xs,lines⟩ hdr)
      (Console.cycle .terminal gas (.running none m)) := by
  let j := base env.stack.length
  have fit : j + 24 ≤ 496 := room a.room
  have small : stop - (packed xs).length < 65536 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) cur.fits
  obtain ⟨t,run,wr⟩ := Entry.Flow.Loop.Extended.mark a.ptr fit cur.ptr small 0
  change Writes s t (j+12) (word (positionOf stop xs)) markRegs at wr
  have len : (word (positionOf stop xs)).length = 2 := rfl
  have k := Control.Stack.Kept.write wr h.frames.fits (.inl ⟨Nat.le_add_right _ _,by omega⟩)
  obtain ⟨next,look⟩ := lowWrite (env:=env) h.toLive src input.suffix cur wr (by omega)
  obtain ⟨g,rfl⟩ := splitGas gas 8
  obtain ⟨u,rep,upper,eq⟩ := Block.silent h.here.rep run g
  have live := k.live (env:=env) h.toLive (wr.reg _ (by decide)) (wr.reg _ (by decide)) rep upper
  have last : Searching w env shadow loc lines textpc%L.matchingNext_36 t u :=
    ⟨live,h.origin.keep (wr.reg _ (by decide)) (wr.reg _ (by decide)) (wr.reg _ (by decide)),
      (wr.reg _ (by decide)).trans h.column,h.frames.fits,
      wr.preserve (by omega) h.frames.size (by simp) (.inr (by omega)),h.frames.cells.keep k.frames⟩
  obtain ⟨q,zs,endPos,row,ok,rest,site,mem⟩ := a.saved
  have saved : Frames.Saved w shadow p t j :=
    ⟨q,zs,endPos,row,ok,rest,Frames.Keep.site k.frames site,wr.preserve (by omega) mem
      (by change j+2+6 ≤ 65536;omega) (.inl (by change j+2+6 ≤ j+12;omega))⟩
  have data := a.data.transfer (t:=t) (fun mem pos => wr.preserve (by omega) mem (by omega) (by omega))
  rw [eq]
  exact validate ⟨a.room,(wr.reg _ (by decide)).trans a.ptr,(wr.reg _ (by decide)).trans a.dest,data,saved⟩
    last next input (wr.bytes (by omega)) look pending (by omega)

/-! The FOR search tracks nesting and NEXT lists. A comma counts only while scanning a list outside strings, comments and DATA. -/

open Spec (scanNext)

variable {x : Token} {list : Bool} {depth : Nat}

inductive Visit
  | nest
  | close
  | skip (list : Bool)
  deriving DecidableEq

open Entry.Flow.Loop.Search (stopList)

def visit (x : Token) (list : Bool) :=
  if x == .keyword .forLoop then Visit.nest
  else if x == .keyword .nextLoop || (list && x == .char ',') then Visit.close
  else Visit.skip (list && !stopList x)

def scanned (depth : Nat) (xs : Code) : Visit → Sum Nat Code
  | .nest => scanNext.loop (depth+1) false (unpack xs)
  | .close => match depth with
    | 0 => .inr (unpack (spaces xs))
    | n+1 => scanNext.loop n true (unpack xs)
  | .skip list => scanNext.loop depth list (unpack xs)

private theorem ordinary (depth : Nat) (list : Bool) (x : Token) (a : Tokens xs) :
    scanNext.loop depth list (x::unpack xs) = scanned depth xs (visit x list) := by
  rw [Entry.Flow.Loop.Search.cons,visit]
  split
  · rfl
  split
  · cases depth with
    | zero => exact congrArg Sum.inr a.source
    | succ => rfl
  rfl

private theorem letters (depth : Nat) (list : Bool)
    (all : ∀ t ∈ ys, visit t list = .skip list) :
    scanNext.loop depth list (ys++unpack xs) = scanNext.loop depth list (unpack xs) := by
  induction ys with
  | nil => rfl
  | cons t ys ih =>
    have eq := all t (by simp)
    rw [visit] at eq
    split at eq
    · contradiction
    split at eq
    · contradiction
    rename_i noF noN
    rw [List.cons_append,Entry.Flow.Loop.Search.cons,ite_eq_right noF,ite_eq_right noN]
    change scanNext.loop _ (_ && !stopList t) _ = _
    rw [Visit.skip.inj eq]
    exact ih (fun u m => all u (by simp [m]))

theorem scanWord (depth : Nat) (list : Bool) (a : Tokens (x::xs)) :
    scanNext.loop depth list (unpack (x::xs)) = scanned depth xs (visit x list) := by
  cases x with
  | char c =>
    change scanNext.loop _ _ (Record.expandByte c ++ unpack xs) = _
    by_cases small : c.toNat ≤ 126
    · rw [Record.expandByte,ite_eq_left small]
      exact ordinary _ _ _ a.tail
    have high : ∀ b : UInt8, 126 < b.toNat → ∀ l : Bool,
        visit (.char (Char.ofNat b.toNat)) l = .skip l ∧
        ∀ t ∈ Record.expandByte (Char.ofNat b.toNat), visit t l = .skip l := by decide +kernel
    specialize high c.toNat.toUInt8
    rw [Statement.char_code a.ok,Entry.Store.Extended.printable_byte (a.ok c (by simp))] at high
    obtain ⟨eq,safe⟩ := high (by omega) list
    rw [eq]
    exact letters _ _ safe
  | _ => exact ordinary _ _ _ a.tail

end GWBasic.Proofs.Text.Loop
