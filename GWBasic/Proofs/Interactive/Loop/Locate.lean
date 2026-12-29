import GWBasic.Proofs.Interactive.Loop.Records

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop.Search

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code spaces scanNext findNext Line)
open Spec.Parser (skipSeparators)
open Store (records)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop n budget : Nat} {xs ys : Code}
  {loc : Option Nat} {ls : List Spec.Line}

theorem scanSpaces (n : Nat) (xs : Code) : scanNext n (spaces xs) = scanNext n xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [spaces,List.dropWhile_cons]
    split
    · rename_i h
      rw [beq_iff_eq] at h
      subst x
      exact ih.trans (by rw [scanNext,scanNext,cons n false (.char ' ')]; rfl)
    rfl

theorem scanSeparators (n : Nat) (xs : Code) :
    scanNext n (skipSeparators xs) = scanNext n xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [skipSeparators,List.dropWhile_cons]
    split
    · rename_i h
      simp only [Bool.or_eq_true,beq_iff_eq] at h
      apply ih.trans
      rcases h with rfl|rfl <;> unfold scanNext <;> conv => rhs; rw [cons]
      all_goals rfl
    rfl

theorem scanBoundary (edge : Boundary xs ys) : scanNext 0 ys = scanNext 0 xs := by
  cases edge with
  | eol | comment => rfl
  | colon =>
    rw [scanSeparators]
    unfold scanNext
    conv => rhs; rw [cons]
    rfl

abbrev allRegs : List XReg := [.X10,.X12,.X4,.X27,.X0,.X5,.X1,.X30,.X6]

def exitPC : Option Spec.Cursor → Int64
  | none => pc%L.unmatchedFor
  | some _ => pc%L.matchingNext_4

def Located (s : Spec.State) (m : CPU.State) : Option Spec.Cursor → Prop
  | none => ∃ loc, Active s loc m 1
  | some p => ∃ stop, Status s p stop m 1 ∧ Cursor stop p.body m

def remaining (xs : Code) (ls : List Line) := size xs + (records ls).length

theorem search (h : Active s loc m 1) (place : Place s.work m stop loc ls)
    (cur : Cursor stop xs m) (src : Reach xs)
    (count : m.get .X6 = .ofNat 64 n) (state : m.get .X5 = flag false)
    (eq : scanNext n ys = scanNext n xs) (fit : n + remaining xs ls ≤ 65536)
    (lo : budget+7+40*remaining xs ls ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.findNext m =
      exec g (exitPC (findNext.search n loc ys ls)) t ∧
      Frame m t allRegs ∧ Located s t (findNext.search n loc ys ls) := by
  induction ls generalizing m gas n stop xs ys loc with
  | nil =>
    change n+size xs ≤ 65536 at fit
    change budget+7+40*size xs ≤ gas at lo
    obtain ⟨g,u,left,step,fu,done⟩ := scan cur (.start src) count state (Nat.le_refl _) fit
      (by omega : budget+5+2+40*size xs ≤ gas)
    rw [findNext.search,eq,scanNext,step]
    cases ans : scanNext.loop n false xs with
    | inr args =>
      rw [ans] at done
      exact ⟨g,u,by omega,rfl,fu.weaken (by decide),stop,⟨h.keep fu,
        place.keep (fu.reg _ (by decide)) rfl,done.2⟩,done.1⟩
    | inl z =>
      rw [ans] at done
      obtain ⟨l,rfl⟩ := splitGas g 5
      obtain ⟨k,t,low,run,ft⟩ := endOfRow (h.keep fu) (place.keep (fu.reg _ (by decide)) rfl) done.1 l
      exact ⟨k,t,by omega,run,(fu.weaken (by decide)).trans (ft.weaken (by decide)),
        loc,(h.keep fu).keep ft⟩
  | cons l post ih =>
    have len : remaining xs (l::post) =
        size xs + (3+size l.body+(records post).length) := by
      have e : (records (l::post)).length = (record l).length + (records post).length := List.length_append
      rw [remaining,e,Store.record_length]
    rw [len] at fit lo
    obtain ⟨g,u,left,step,fu,done⟩ := scan cur (.start src) count state (Nat.le_refl _)
      (by omega : n+size xs ≤ 65536)
      (by omega : budget+27+40*(size l.body+(records post).length)+2+40*size xs ≤ gas)
    rw [findNext.search,eq,scanNext,step]
    cases ans : scanNext.loop n false xs with
    | inr args =>
      rw [ans] at done
      exact ⟨g,u,by omega,rfl,fu.weaken (by decide),stop,⟨h.keep fu,
        place.keep (fu.reg _ (by decide)) rfl,done.2⟩,done.1⟩
    | inl z =>
      rw [ans] at done
      have rel := h.keep fu
      have atRow := place.keep (fu.reg _ (by decide)) rfl
      have body : Store.CodeOK l.body := by
        cases atRow with
        | @stored pre prev rest cut _ _ =>
          exact Store.source_ok (rel.valid.source _ (by rw [cut]; simp))
      have len' := leading_size body
      obtain ⟨q,t,last,low,run,ft,ht,ct,zero⟩ := nextRow rel atRow done.1
        (by unfold remaining; omega :
          budget+7+40*remaining (spaces l.body) post+20+5*leading (packed l.body) ≤ g)
      have bound := done.2.2
      obtain ⟨k,v,fuel,finish,fv,endState⟩ := ih ht.active ht.place ct ht.source.spaces
        ((ft.reg _ (by decide)).trans done.2.1) zero (scanSpaces z l.body).symm
        (by unfold remaining; omega) low
      exact ⟨k,v,fuel,run.trans finish,((fu.weaken (by decide)).trans
        (ft.weaken (by decide))).trans fv,endState⟩

theorem range (h : Active s loc m 1) (place : Place s.work m stop loc ls)
    (buf : Buffer stop xs m) : remaining xs ls ≤ 63240 := by
  have bound := buf.bound
  unfold remaining
  cases place with
  | direct =>
    change size xs + 0 ≤ _; omega
  | @stored pre l post split _ _ =>
    have fits := (h.suffix split).2.1
    have low : 1024 ≤ Store.start pre := Nat.le_add_right _ _
    have len : (records (l::ls)).length = (record l).length+(records ls).length := List.length_append
    rw [len] at fits
    omega

def allowance (p : Spec.Cursor) := if p.line.isSome then 2530000 else 100000

theorem locate (h : Status s p stop m 1) (cur : Cursor stop xs m)
    (edge : Boundary xs p.body) (src : Reach xs)
    (depth : m.get .X6 = 0) (list : m.get .X5 = 0)
    (lo : budget+allowance p ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.findNext m =
      exec g (exitPC (findNext p)) t ∧
      Frame m t allRegs ∧ Located s t (findNext p) := by
  have := range h.active h.place cur.toBuffer
  apply search (n := 0) h.active h.place cur src depth list (scanBoundary edge) (by rw [Nat.zero_add]; omega)
  unfold allowance at lo
  split at lo
  · omega
  rename_i direct
  have empty : p.following = [] := by
    cases p with
    | mk l body ls =>
      obtain ⟨_,place,_⟩ := h
      dsimp only at place direct ⊢
      cases place <;> first | rfl | contradiction
  have := cur.bound
  rw [remaining,empty]
  change budget+7+40*(size xs + 0) ≤ _; omega

end GWBasic.Proofs.Interactive.Entry.Flow.Loop.Search
