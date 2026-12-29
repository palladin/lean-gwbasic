import GWBasic.Proofs.Interactive.Loop.Finish
import GWBasic.Proofs.Interactive.Loop.Name
import GWBasic.Proofs.Interactive.Control.PopSub

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Spec (Code Value spaces Counter iterate)
open Spec.Parser (skipSeparators)
open Packed Arithmetic

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop : Nat} {xs : Code}
  {fs : List Spec.Frame}

def leave (p : Spec.Cursor) (xs : Code) (fs : List Spec.Frame) (s : Spec.State) :=
  match xs with
  | .char ',' :: more => iterate.loop .terminal fs { p with body := spaces more } s
  | [] | .char ':' :: _ | .char '\'' :: _ =>
    Spec.advance .terminal s { p with body := skipSeparators xs }
  | _ => Spec.report .terminal s p.line .syntaxError

def post (p : Spec.Cursor) (tail : Code) (c : Counter) (fs : List Spec.Frame)
    (s : Spec.State) (v : Value) :=
  let t := update s c v
  if !Spec.pastLimit v c.bound c.stride then
    Spec.advance .terminal { t with stack := .loop c :: fs } c.resume
  else leave p tail fs {t with stack := fs}

/-- The explicit stack argument of iterate.loop is authoritative while
searching for the matching frame. The old list in the state is unused. -/
theorem evaluation (s : Spec.State) (p : Spec.Cursor) (xs : Code) (c : Counter)
    (fs old : List Spec.Frame) (ev : Spec.Evaluation Value) :
    Spec.evaluate .terminal {s with stack := old} p.line ev (post p xs c fs) =
      Spec.evaluate .terminal s p.line ev (post p xs c fs) := by
  induction ev generalizing s with
  | ok => rfl
  | error => rfl
  | overflow _ ih =>
    exact congrArg (Spec.emit "Overflow\r\n") (ih {s with column := 0})
  | divisionByZero _ ih =>
    exact congrArg (Spec.emit "Division by zero\r\n") (ih {s with column := 0})

def cost (p : Spec.Cursor) (fs : List Spec.Frame) :=
  Expression.reserve p + 500 + 30000 * fs.length

def Seek (fs : List Spec.Frame) : Prop :=
  ∀ {s p stop m gas}, Status {s with stack := fs} p stop m →
    Cursor stop p.body m → cost p fs ≤ gas →
    Sim (iterate.loop .terminal fs p s) (exec gas pc%L.seekLoop m)

private theorem ordinaryEnd (h : Status s p stop m) (cur : Cursor stop xs m)
    (src : Reach xs) (nc : ¬∃ ys, xs = .char ',' :: ys) (lo : Expression.reserve p + 6 ≤ gas) :
    Sim (leave p xs fs s) (exec gas pc%L.afterStatement m) := by
  have room := Expression.reserve_le p
  by_cases empty : (splitArgs xs).1 = []
  · cases split_boundary_part empty with
    | eol => exact afterStatement h.active h.place src cur .eol (by omega)
    | comment => exact afterStatement h.active h.place src cur .comment (by omega)
    | colon => exact afterStatement h.active h.place src.separators cur .colon (by omega)
  have miss := mt (split_empty cur.ok).mpr empty
  have different (b : UInt8) (neq : head xs ≠ b) : m.get .X1 ≠ CPU.widen b :=
    by rw [cur.val,ne_eq,Scan.byte_eq]; exact neq
  have nz : m.get .X1 ≠ 0#64 := different 0 (fun e => miss (.inl e))
  have nq : m.get .X1 ≠ 39#64 := different 39 (fun e => miss (.inr (.inl e)))
  have nd : m.get .X1 ≠ 58#64 := different 58 (fun e => miss (.inr (.inr e)))
  have invalid : leave p xs fs s = Spec.report .terminal s p.line .syntaxError := by
    rw [leave]
    · exact fun ys eq => nc ⟨ys,eq⟩
    · exact mt (head_zero cur.ok).mpr fun e => miss (.inl e)
    · exact fun ys eq => miss (.inr (.inr ((head_colon cur.ok).mpr ⟨ys,eq⟩)))
    · exact fun ys eq => miss (.inr (.inl ((head_quote cur.ok).mpr ⟨ys,eq⟩)))
  obtain ⟨l,rfl⟩ := splitGas gas 6
  rw [invalid]
  execute_pc L.afterStatement .. L.afterStatement_4
  rw [ite_eq_right (by simp [compared_eq,nz])]
  execute_pc L.afterStatement_8 .. L.afterStatement_12
  rw [ite_eq_right (by simp [compared_eq,get_compared,nq])]
  execute_pc L.afterStatement_16 .. L.afterStatement_20
  rw [ite_eq_left (by simp [compared_eq,get_compared,nd])]
  exact Expression.diagnostic .syntaxError (h.keep (Frame.refl (rs := [])).cmp.cmp.cmp) (by omega)

verify_pc L.nextLoop
verify_pc L.loopResult_20 .. L.loopResult_32

private theorem next (ih : Seek fs) (h : Status s p stop m)
    (cur : Cursor stop xs m) (src : Reach xs) (stack : s.stack = fs)
    (lo : cost p fs + 11520 ≤ gas) :
    Sim (leave p xs fs s) (exec gas pc%L.loopResult_24 m) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  execute_pc L.loopResult_24 .. L.loopResult_28
  have cmp : (compared m .X1 44).equal = true ↔ ∃ ys, xs = .char ',' :: ys := by
    rw [compared_eq,beq_iff_eq,cur.val]
    exact (Scan.byte_eq (v := 44)).trans (head_char cur.ok (by decide) (by decide))
  let a := compared m .X1 44
  have fa : Frame m a [] := Frame.refl.cmp
  by_cases comma : ∃ ys, xs = .char ',' :: ys
  · rw [ite_eq_left (cmp.mpr comma)]
    obtain ⟨ys,rfl⟩ := comma
    obtain ⟨g,rfl⟩ := splitGas k 1
    have := cur.toBuffer.tail.bound
    have len : leading (packed ys) ≤ size ys := leading_le _
    obtain ⟨l,rfl⟩ : ∃ l, g = l+5+leading (packed ys)*5+1 :=
      ⟨g-(6+leading (packed ys)*5),by omega⟩
    obtain ⟨t,run,ft,ct⟩ := Expression.nextCall (cur.keep fa).toBuffer (cur.keep fa).ptr
      rfl pc%L.seekLoop l
    change exec _ _ (a.put .X30 pc%L.seekLoop) = _ at run
    rw [more (step%L.nextLoop _),run,leave]
    have state : {s with stack := fs} = s := by rw [← stack]
    apply ih (s := s) _ ct
    · change cost p fs ≤ l; omega
    rw [state]
    exact ⟨((h.keep fa).keep ft).active,((h.keep fa).keep ft).place,src.tail.spaces⟩
  unfold cost at lo
  obtain ⟨l,rfl⟩ := splitGas k 1
  rw [ite_eq_right (mt cmp.mp comma),more (step%L.loopResult_32 _)]
  exact ordinaryEnd (h.keep fa) (cur.keep fa) src comma (by omega)

theorem success (ih : Seek fs) (src : Reach xs) (p : Spec.Cursor) (c : Counter) :
    Success p xs c fs (cost p fs + 11530) (post p xs c fs) := by
  intro s stop m gas v h cur stack ptr lo
  have baseCost := Expression.reserve_le p
  have fit := topRoom h.active stack
  rw [post,resultPC]
  cases past : Spec.pastLimit v c.bound c.stride with
  | false =>
    simp only [Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
    have eq : (update s c v).stack = .loop c :: fs := stack
    rw [← eq]
    unfold cost at lo
    exact resume h.active (saved h.active stack) ptr (by omega) (by omega)
  | true =>
    simp only [Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
    obtain ⟨k,rfl⟩ := splitGas gas 1
    obtain ⟨l,rfl⟩ := splitGas k 5
    obtain ⟨t,run,ht,ct,_,_⟩ := Stack.drop h cur stack ptr pc%L.loopResult_24 l
    change exec _ _ (m.put .X30 pc%L.loopResult_24) = _ at run
    rw [more (step%L.loopResult_20 _),run]
    exact next ih ht ct src rfl (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
