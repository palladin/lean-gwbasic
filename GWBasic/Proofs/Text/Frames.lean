import GWBasic.Proofs.Text.Statement.Limits
import GWBasic.Proofs.Text.Control.Lookup
import GWBasic.Proofs.Interactive.Control.Stack
import GWBasic.Proofs.Text.Runtime

/-! A saved continuation points either into the direct command buffer or
into a row in the packed program. Both FOR and GOSUB store this pointer.
Variable updates can change the scalar bank and heap independently. -/

namespace GWBasic.Proofs.Text.Frames

open AArch64 Interactive
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Flow.Stack (base count word savedBytes tagOf Parameters)
open Interactive.Entry
open Statement (Fragment Rest code code_bound)
open Control (Position)
open Spec (Code)

inductive Site (w shadow : Spec.Workspace) (r : Fragment) (s : CPU.State) :
    Option Nat → List Spec.Line → Nat → Nat → Prop where
  | direct (buffer : bytesAt s 61440 (code r.origin ++ [0])) :
      Site w shadow r s none [] r.stop 0
  | stored {pre post} (position : Position w shadow pre (r.origin::post)) :
      Site w shadow r s (some r.origin.number) (post.map Row.source)
        (Control.address pre + 2 + (code r.origin).length) (Control.address pre)

def Saved (w shadow : Spec.Workspace) (p : Spec.Cursor) (m : CPU.State) (i : Nat) :=
  ∃ (r : Fragment) (xs : Code) (last row : Nat),
    CodeOK r.encoded.body ∧ Rest r xs p.body ∧
    Site w shadow r m p.line p.following last row ∧
    bytesAt m (i+2) (savedBytes (Entry.Flow.address last xs) row (p.line.getD 0))

def CounterAt (w shadow : Spec.Workspace) (c : Spec.Counter) (m : CPU.State) (i : Nat) (tag : UInt8) :=
  ∃ (j : Fin 26) (k : Spec.NumericType) (r : Fragment) (last row : Nat), tag = tagOf j k ∧ Parameters c m i j k ∧
    CodeOK r.encoded.body ∧ r.source.body = c.exit.body ∧
    Site w shadow r m c.exit.line c.exit.following last row ∧
    bytesAt m (i+12) (word (Entry.Flow.address last r.encoded.body)) ∧
    ∀ x tail, Spec.variable? c.exit.body = some (x,tail) → x = c.name

/-- The subroutine and loop stack shares a 24-byte layout. RETURN
only inspects the tag of a loop while unwinding to the enclosing call. -/
inductive Cell (w shadow : Spec.Workspace) (m : CPU.State) (i : Nat) : Spec.Frame → Prop where
  | sub {p} (tag : bytesAt m i [0]) (cursor : Saved w shadow p m i) : Cell w shadow m i (.sub p)
  | loop {c : Spec.Counter} {tag : UInt8} (ne : tag ≠ 0) (slot : bytesAt m i [tag]) (cursor : Saved w shadow c.resume m i)
      (data : CounterAt w shadow c m i tag) :
      Cell w shadow m i (.loop c)

inductive Cells (w shadow : Spec.Workspace) (m : CPU.State) : List Spec.Frame → Prop where
  | nil : Cells w shadow m []
  | cons {f fs} (head : Cell w shadow m (base fs.length) f) (tail : Cells w shadow m fs) :
      Cells w shadow m (f :: fs)

/-- A FOR search reserves one physical slot before its exit address is
known. Only completed frames are available to RETURN and NEXT. -/
structure Represents (w shadow : Spec.Workspace) (fs : List Spec.Frame) (m : CPU.State)
    (reservedSlots : Nat := 0) : Prop where
  fits : fs.length ≤ Spec.frameLimit
  size : bytesAt m 877 [count (fs.length + reservedSlots)]
  cells : Cells w shadow m fs

variable {p : Spec.Cursor} {m t : CPU.State} {w shadow : Spec.Workspace}
  {fs : List Spec.Frame} {i : Nat}

/-- A direct command ends before the answer token buffer at 63240. -/
def Keep (m t : CPU.State) (top : Nat) :=
  ∀ {i bs}, bytesAt m i bs →
    (256 ≤ i ∧ i + bs.length ≤ top ∨ 61440 ≤ i ∧ i + bs.length ≤ 63240) → bytesAt t i bs

theorem Keep.lower {j} (h : Keep m t i) (le : j ≤ i) : Keep m t j := by
  intro a bs mem range
  exact h mem (by omega)

theorem Keep.site {r loc lines last row} (h : Keep m t i)
    (src : Site w shadow r m loc lines last row) : Site w shadow r t loc lines last row := by
  cases src with
  | direct buf =>
    have := code_bound r.origin
    exact .direct (h buf (.inr ⟨Nat.le_refl _,by simp;omega⟩))
  | stored pos => exact .stored pos

theorem Keep.saved (h : Keep m t (i+24)) (cursor : Saved w shadow p m i) (lo : 256 ≤ i) :
    Saved w shadow p t i := by
  obtain ⟨r,xs,last,row,ok,rest,loc,atPtr⟩ := cursor
  exact ⟨r,xs,last,row,ok,rest,h.site loc,h atPtr (.inl ⟨by omega,by change i+2+6 ≤ i+24;omega⟩)⟩

theorem Keep.counter {c : Spec.Counter} {tag : UInt8} (h : Keep m t (i+24))
    (data : CounterAt w shadow c m i tag) (lo : 256 ≤ i) : CounterAt w shadow c t i tag := by
  obtain ⟨j,k,r,stop,row,eq,params,buf,src,ori,exit,check⟩ := data
  refine ⟨j,k,r,stop,row,eq,?_,buf,src,h.site ori,h exit (.inl ⟨by omega,by simp [word]⟩),check⟩
  refine ⟨params.name,params.narrow,params.boundKind,params.stepKind,
    h params.width (.inl ⟨by omega,by simp⟩),h params.bound (.inl ⟨by omega,?_⟩),
    h params.sign (.inl ⟨by omega,by simp⟩),h params.stride (.inl ⟨by omega,?_⟩)⟩
  all_goals rw [Packed.size,storageValue_kind]; cases k <;> first
    | rw [params.boundKind]; simp [Packed.bytes]
    | rw [params.stepKind]; simp [Packed.bytes]

theorem Cells.keep (c : Cells w shadow m fs) (h : Keep m t (base fs.length)) : Cells w shadow t fs := by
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

theorem Represents.empty (flag : bytesAt m 877 [0]) : Represents w shadow [] m :=
  ⟨by decide,flag,.nil⟩

theorem Represents.same {d} (st : Represents w shadow fs m d) (mem : t.mem = m.mem) : Represents w shadow fs t d :=
  ⟨st.fits,st.size.same mem,st.cells.keep (fun buf _ => buf.same mem)⟩

theorem Represents.preserve (st : Represents w shadow fs m)
    (keep : ∀ {i bs}, bytesAt m i bs →
      (256 ≤ i ∧ i + bs.length ≤ 496 ∨ i = 877 ∧ bs.length = 1 ∨
       61440 ≤ i ∧ i + bs.length ≤ 63240) → bytesAt t i bs) : Represents w shadow fs t := by
  have fits := st.fits
  unfold Spec.frameLimit at fits
  refine ⟨st.fits,keep st.size (.inr (.inl ⟨rfl,rfl⟩)),st.cells.keep ?_⟩
  intro a bs mem window
  unfold base at window
  exact keep mem (by omega)

theorem Represents.transfer {w' packed : Spec.Workspace} (st : Represents w shadow fs m)
    (src : w'.lines = w.lines) (mem : packed.lines = shadow.lines) : Represents w' packed fs m := by
  have move {r loc lines last row} (h : Site w shadow r m loc lines last row) :
      Site w' packed r m loc lines last row := by
    cases h with
    | direct buf => exact .direct buf
    | stored p => exact .stored ⟨src.trans p.source,mem.trans p.storage⟩
  have copy {p i} (c : Saved w shadow p m i) : Saved w' packed p m i := by
    obtain ⟨r,xs,last,row,ok,rest,loc,ptr⟩ := c
    exact ⟨r,xs,last,row,ok,rest,move loc,ptr⟩
  refine ⟨st.fits,st.size,?_⟩
  have cs := st.cells
  clear st
  induction cs with
  | nil => exact .nil
  | cons a _ ih =>
    refine .cons ?_ ih
    cases a with
    | sub tag c => exact .sub tag (copy c)
    | loop ne slot c data =>
      obtain ⟨j,k,r,last,row,key,params,ok,body,loc,ptr,check⟩ := data
      exact .loop ne slot (copy c) ⟨j,k,r,last,row,key,params,ok,body,move loc,ptr,check⟩

end GWBasic.Proofs.Text.Frames
