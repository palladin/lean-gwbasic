import GWBasic.Proofs.Interactive.Control.Cursor
import GWBasic.Proofs.Interactive.Packed.Scalar
import GWBasic.Proofs.Interactive.Lexical.Capacity

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Spec (Code)
open Spec.Parser (skipSeparators)

/-- What the machine sees at the end of a parsed statement and
what the parser returns as input to the next statement. -/
inductive Boundary : Code → Code → Prop
  | eol : Boundary [] []
  | comment {xs} : Boundary (.char '\'' :: xs) (.char '\'' :: xs)
  | colon {xs} : Boundary (.char ':' :: xs) (skipSeparators xs)

namespace Stack

/-- Zero in the record field denotes a direct command. For stored code
we save the exact record together with the continuation in that line. -/
inductive Origin (lines : List Spec.Line) (stop : Nat) :
    Option Nat → List Spec.Line → Nat → Prop where
  | direct (high : 61440 ≤ stop) : Origin lines stop none [] 0
  | stored {pre l post} (split : lines = pre ++ l :: post)
      (endPtr : Store.start pre + (record l).length = stop + 1) :
      Origin lines stop (some l.number) post (Store.start pre)

def base (depth : Nat) := 256 + 24 * depth
def count (depth : Nat) := (24 * depth).toUInt8
def word (n : Nat) : List UInt8 := [n.toUInt8, (n/256).toUInt8]

def savedBytes (ptr recordAddr line : Nat) := word ptr ++ word recordAddr ++ word line

/-- X4 points at a delimiter. The source continuation has already
consumed that delimiter. The two forms agree via Boundary. -/
def Saved (ls : List Spec.Line) (p : Spec.Cursor) (m : CPU.State) (i : Nat) :=
  ∃ stop xs row, Buffer stop xs m ∧ Boundary xs p.body ∧ Reach p.body ∧
    Origin ls stop p.line p.following row ∧
    bytesAt m (i+2) (savedBytes (address stop xs) row (p.line.getD 0))

def tagOf (j : Fin 26) (k : Spec.NumericType) := (slot j k / 2 - 255).toUInt8

/-- The nonzero tag encodes a scalar slot. The two packed values are
never doubles. The end of the bound's slot holds the NEXT address. -/
structure Parameters (c : Spec.Counter) (m : CPU.State) (i : Nat)
    (j : Fin 26) (k : Spec.NumericType) : Prop where
  name : c.name = ⟨Char.ofNat (65+j.val),k⟩
  narrow : k ≠ .double
  boundKind : c.bound.kind = k
  stepKind : c.stride.kind = k
  width : bytesAt m (i+1) [(Packed.bytes k).toUInt8]
  bound : bytesAt m (i+8) (valueBytes (storageValue c.bound))
  sign : bytesAt m (i+15) [if c.stride.negative then 1 else 0]
  stride : bytesAt m (i+16) (valueBytes (storageValue c.stride))

def CounterAt (ls : List Spec.Line) (c : Spec.Counter) (m : CPU.State) (i : Nat) (tag : UInt8) :=
  ∃ j k stop row, tag = tagOf j k ∧ Parameters c m i j k ∧
    Buffer stop c.exit.body m ∧ Reach c.exit.body ∧ Origin ls stop c.exit.line c.exit.following row ∧
    bytesAt m (i+12) (word (address stop c.exit.body)) ∧
    ∀ x tail, Spec.variable? c.exit.body = some (x,tail) → x = c.name

/-- The subroutine and loop stack shares a 24-byte layout. RETURN
only inspects the tag of a loop while unwinding to the enclosing call. -/
inductive Cell (ls : List Spec.Line) (m : CPU.State) (i : Nat) : Spec.Frame → Prop where
  | sub {p} (tag : bytesAt m i [0]) (cursor : Saved ls p m i) : Cell ls m i (.sub p)
  | loop {c : Spec.Counter} {tag : UInt8} (ne : tag ≠ 0) (slot : bytesAt m i [tag]) (cursor : Saved ls c.resume m i)
      (data : CounterAt ls c m i tag) :
      Cell ls m i (.loop c)

inductive Cells (ls : List Spec.Line) (m : CPU.State) : List Spec.Frame → Prop where
  | nil : Cells ls m []
  | cons {f fs} (head : Cell ls m (base fs.length) f) (tail : Cells ls m fs) :
      Cells ls m (f :: fs)

/-- A FOR search reserves one physical slot before its exit address is
known. Only completed frames are available to RETURN and NEXT. -/
structure Represents (ls : List Spec.Line) (fs : List Spec.Frame) (m : CPU.State)
    (reservedSlots : Nat := 0) : Prop where
  fits : fs.length ≤ Spec.frameLimit
  size : bytesAt m 877 [count (fs.length + reservedSlots)]
  cells : Cells ls m fs

variable {p : Spec.Cursor} {m t : CPU.State} {ls : List Spec.Line} {fs : List Spec.Frame} {i : Nat}

/-- A write may change the scalar bank and expression scratch space
without touching the live frames, the listing or the direct command. -/
def Keep (m t : CPU.State) (top : Nat) :=
  ∀ {i bs}, bytesAt m i bs →
    (256 ≤ i ∧ i + bs.length ≤ top ∨ 1024 ≤ i ∧ i + bs.length ≤ 63240) → bytesAt t i bs

theorem Keep.lower {j} (h : Keep m t i) (le : j ≤ i) : Keep m t j := by
  intro a bs mem range
  exact h mem (by omega)

theorem Keep.saved (h : Keep m t (i+24)) (cursor : Saved ls p m i) (lo : 256 ≤ i) :
    Saved ls p t i := by
  obtain ⟨stop,xs,row,buf,edge,src,place,held⟩ := cursor
  exact ⟨stop,xs,row,buf.preserve (fun bytes l r => h bytes (.inr ⟨l,r⟩)),
    edge,src,place,h held (.inl ⟨by omega,by change i+2+6 ≤ i+24; omega⟩)⟩

theorem Keep.counter {c : Spec.Counter} {tag : UInt8} (h : Keep m t (i+24))
    (data : CounterAt ls c m i tag) (lo : 256 ≤ i) : CounterAt ls c t i tag := by
  obtain ⟨j,k,stop,row,eq,params,buf,src,ori,exit,check⟩ := data
  refine ⟨j,k,stop,row,eq,?_,buf.preserve (fun bytes l r => h bytes (.inr ⟨l,r⟩)),
    src,ori,h exit (.inl ⟨by omega,by simp [word]⟩),check⟩
  refine ⟨params.name,params.narrow,params.boundKind,params.stepKind,
    h params.width (.inl ⟨by omega,by simp⟩),h params.bound (.inl ⟨by omega,?_⟩),
    h params.sign (.inl ⟨by omega,by simp⟩),h params.stride (.inl ⟨by omega,?_⟩)⟩
  all_goals rw [Packed.size,storageValue_kind]; cases k <;> first
    | rw [params.boundKind]; simp [Packed.bytes]
    | rw [params.stepKind]; simp [Packed.bytes]

theorem Cells.keep (c : Cells ls m fs) (h : Keep m t (base fs.length)) : Cells ls t fs := by
  induction c with
  | nil => exact .nil
  | @cons f fs head rest ih =>
    rw [List.length_cons,show base (fs.length+1) = base fs.length + 24 by unfold base; omega] at h
    have low : 256 ≤ base fs.length := by unfold base; omega
    refine .cons ?_ (ih (h.lower (by omega)))
    cases head with
    | sub tag cursor =>
      exact .sub (h tag (.inl ⟨low,by simp⟩)) (h.saved cursor low)
    | loop ne slot cursor data =>
      exact .loop ne (h slot (.inl ⟨low,by simp⟩)) (h.saved cursor low) (h.counter data low)

theorem Represents.empty (flag : bytesAt m 877 [0]) : Represents ls [] m :=
  ⟨by decide,flag,.nil⟩

theorem Represents.same {d} (st : Represents ls fs m d) (mem : t.mem = m.mem) : Represents ls fs t d :=
  ⟨st.fits,st.size.same mem,st.cells.keep (fun buf _ => buf.same mem)⟩

theorem Represents.preserve (st : Represents ls fs m)
    (keep : ∀ {i bs}, bytesAt m i bs →
      (256 ≤ i ∧ i + bs.length ≤ 496 ∨ i = 877 ∧ bs.length = 1 ∨
       1024 ≤ i ∧ i + bs.length ≤ 63240) → bytesAt t i bs) : Represents ls fs t := by
  have fits := st.fits
  unfold Spec.frameLimit at fits
  refine ⟨st.fits,keep st.size (.inr (.inl ⟨rfl,rfl⟩)),st.cells.keep ?_⟩
  intro a bs mem window
  unfold base at window
  exact keep mem (by omega)

theorem Represents.scratch {a : Nat} (st : Represents ls fs m) (lo : 64000 ≤ a)
    (hi : a < 65536) (b : UInt8) : Represents ls fs (m.write (.ofNat 64 a) b) :=
  st.preserve fun buf window => buf.write (by omega) hi (.inr (by omega))

end Stack

end GWBasic.Proofs.Interactive.Entry.Flow
