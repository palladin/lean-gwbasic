import GWBasic.Proofs.Text.Expression.Binary.Simple
import GWBasic.Proofs.Text.Expression.Binary.Logical

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Kraken.AArch64 (MachineData)
open Interactive.Entry.Flow (head)
open Statement (Fragment delimiter)
open Spec (Code spaces Datum)

variable {t : CPU.State} {d : MachineData} {r : Fragment} {xs ys : Code} {a : Nat} {c : Char}
  {v : Datum} {b : UInt8}

namespace Binary

open Spec (Relation)
open Spec.Expression (Infix)
open Incoming (priority)
open Interactive.Entry.Store (tag)
open Interactive.Entry.Flow (head_cons)

variable {op : Infix} {tail : Code}

/-! Both spellings of a two-character comparison select the same
relation. Spaces can occur between the two signs. -/

inductive Pair : Char → Char → Relation → Prop
  | le1 : Pair '<' '=' .le
  | le2 : Pair '=' '<' .le
  | ge1 : Pair '>' '=' .ge
  | ge2 : Pair '=' '>' .ge
  | ne1 : Pair '<' '>' .ne
  | ne2 : Pair '>' '<' .ne

theorem pair {d : Char} {rel : Relation} (h : Input r (.char c::xs)) (sign : Pair c d rel)
    (second : spaces xs = .char d :: ys) : Decoded r (.char c::xs) := by
  obtain ⟨mid,fst,start⟩ := h.punct (by cases sign <;> decide)
  rw [second] at mid fst
  obtain ⟨input,snd,next⟩ := mid.punct (by cases sign <;> decide)
  have tail : spaces (args xs) = .char d :: args ys := by
    rw [←trimmed h.toTail.toTokens.tail,second,next]
  refine ⟨.arithmetic (.test rel),args ys,spaces ys,?_,input,fst.trans snd,
    trimmed mid.toTail.toTokens.tail,.first rfl (by cases sign <;> rfl) ?_⟩
  · rw [start,Incoming.unroll _ (by cases sign <;> intro t <;> simp)]
    cases sign <;> simp only [Incoming.arithmetic,Spec.Parser.operator?,tail] <;> rfl
  · rw [second]
    exact .two (by unfold joins;cases sign <;> decide) (by cases sign <;> rfl)

/-! A repeated sign starts the next operand. The interpreter consumes
a second sign only when it is different from the first. -/

inductive SingleSign : Char → Relation → Prop
  | lt : SingleSign '<' .lt
  | eq : SingleSign '=' .eq
  | gt : SingleSign '>' .gt

theorem comparison {rel : Relation} (h : Input r (.char c::xs)) (sign : SingleSign c rel)
    (stop : ¬joins (.arithmetic (.test rel)) c.toNat.toUInt8 (head (spaces xs))) :
    Decoded r (.char c::xs) := by
  obtain ⟨after,used,start⟩ := h.punct (by cases sign <;> decide)
  refine ⟨.arithmetic (.test rel),args (spaces xs),spaces xs,?_,after,used,after.spaces.symm,
    .first rfl (by cases sign <;> rfl) (.one stop (by cases sign <;> rfl))⟩
  have tokens := after.toTail.toTokens
  rw [start,Incoming.unroll _ (by cases sign <;> intro t <;> simp)]
  have lt : head (spaces xs) = 60 ↔ ∃ ts, args (spaces xs) = .char '<'::ts := tokens.begins 60
  have eq : head (spaces xs) = 61 ↔ ∃ ts, args (spaces xs) = .char '='::ts := tokens.begins 61
  have gt : head (spaces xs) = 62 ↔ ∃ ts, args (spaces xs) = .char '>'::ts := tokens.begins 62
  have rest := trimmed h.toTail.toTokens.tail
  have op : Spec.Parser.operator? 5 (.char c::args xs) = some (.test rel,args (spaces xs)) := by
    unfold Spec.Parser.operator?
    split <;> try contradiction
    case h_8 => rename_i no; exact False.elim (no _ _ rfl rfl)
    rename_i e
    cases e
    dsimp only
    rw [←rest]
    split <;> cases sign <;> first | contradiction | rfl | skip
    all_goals first
      | have yes := lt.mpr ⟨_,by assumption⟩
        exact False.elim (stop ⟨rfl,.inl yes,by rw [yes];decide⟩)
      | have yes := eq.mpr ⟨_,by assumption⟩
        exact False.elim (stop ⟨rfl,.inr (.inl yes),by rw [yes];decide⟩)
      | have yes := gt.mpr ⟨_,by assumption⟩
        exact False.elim (stop ⟨rfl,.inr (.inr yes),by rw [yes];decide⟩)
  rw [Incoming.arithmetic,op]
  cases sign <;> rfl

/-! The first comparison sign determines which following signs
can combine with it, even when separated by spaces. -/

theorem lt (h : Input r (.char '<'::xs)) : Decoded r (.char '<'::xs) := by
  have tokens := h.toTail.toTokens.tail.rest
  by_cases equal : head (spaces xs) = 61
  · obtain ⟨ys,e⟩ : ∃ ys, spaces xs = .char '='::ys := Control.Path.symbol tokens equal
    exact pair h .le1 e
  by_cases greater : head (spaces xs) = 62
  · obtain ⟨ys,e⟩ : ∃ ys, spaces xs = .char '>'::ys := Control.Path.symbol tokens greater
    exact pair h .ne1 e
  apply comparison h .lt
  rintro ⟨_,sign,ne⟩
  change head (spaces xs) ≠ 60 at ne
  rcases sign with a | a | a <;> contradiction

theorem eq (h : Input r (.char '='::xs)) : Decoded r (.char '='::xs) := by
  have tokens := h.toTail.toTokens.tail.rest
  by_cases less : head (spaces xs) = 60
  · obtain ⟨ys,e⟩ : ∃ ys, spaces xs = .char '<'::ys := Control.Path.symbol tokens less
    exact pair h .le2 e
  by_cases greater : head (spaces xs) = 62
  · obtain ⟨ys,e⟩ : ∃ ys, spaces xs = .char '>'::ys := Control.Path.symbol tokens greater
    exact pair h .ge2 e
  apply comparison h .eq
  rintro ⟨_,sign,ne⟩
  change head (spaces xs) ≠ 61 at ne
  rcases sign with a | a | a <;> contradiction

theorem gt (h : Input r (.char '>'::xs)) : Decoded r (.char '>'::xs) := by
  have tokens := h.toTail.toTokens.tail.rest
  by_cases less : head (spaces xs) = 60
  · obtain ⟨ys,e⟩ : ∃ ys, spaces xs = .char '<'::ys := Control.Path.symbol tokens less
    exact pair h .ne2 e
  by_cases equal : head (spaces xs) = 61
  · obtain ⟨ys,e⟩ : ∃ ys, spaces xs = .char '='::ys := Control.Path.symbol tokens equal
    exact pair h .ge1 e
  apply comparison h .gt
  rintro ⟨_,sign,ne⟩
  change head (spaces xs) ≠ 62 at ne
  rcases sign with a | a | a <;> contradiction

/-! The physical operator test coincides with the source parser
on every non-delimiter byte in an aligned expression. -/

theorem compressed (h : Input r xs) (active : head xs = 243 ∨ head xs = 238 ∨ head xs = 239) :
    Decoded r xs := by
  cases xs with
  | nil => rcases active with e|e|e <;> contradiction
  | cons t xs =>
    rw [head_cons] at active
    cases t with
    | keyword v =>
      cases v <;> first | exact modulo h | rcases active with e|e|e <;> contradiction
    | char c =>
      have same := Interactive.Entry.Store.Extended.printable_byte (h.ok c (by simp))
      change c.toNat.toUInt8 = 243 ∨ c.toNat.toUInt8 = 238 ∨ c.toNat.toUInt8 = 239 at active
      rcases active with e|e|e
      · have known := h.known c (by simp)
        rw [e] at known
        rcases known with small|mark
        · rw [←same,e] at small;contradiction
        · contradiction
      · have eq : c = Char.ofNat 238 := by rw [←Statement.char_code h.ok,e];rfl
        subst c;exact andBits h
      · have eq : c = Char.ofNat 239 := by rw [←Statement.char_code h.ok,e];rfl
        subst c;exact orBits h
    | numeric v => cases v <;> simp [tag,tokenBytes,Spec.Value.kind] at active
    | _ => rcases active with e|e|e <;> contradiction

theorem decode (h : Input r xs) (active : priority (head xs) ≠ 39) : Decoded r xs := by
  have select : ∀ b : UInt8, priority b ≠ 39 →
      b = 94 ∨ b = 42 ∨ b = 47 ∨ b = 92 ∨ b = 43 ∨ b = 45 ∨ b = 60 ∨ b = 61 ∨ b = 62 ∨
      b = 243 ∨ b = 238 ∨ b = 239 := by decide +kernel
  rcases select _ active with e|e|e|e|e|e|e|e|e|e
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '^' :: ys := Control.Path.symbol h.toTail.toTokens e
    exact simple h .power
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '*' :: ys := Control.Path.symbol h.toTail.toTokens e
    exact simple h .times
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '/' :: ys := Control.Path.symbol h.toTail.toTokens e
    exact simple h .divide
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '\\' :: ys := Control.Path.symbol h.toTail.toTokens e
    exact simple h .quotient
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '+' :: ys := Control.Path.symbol h.toTail.toTokens e
    exact simple h .plus
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '-' :: ys := Control.Path.symbol h.toTail.toTokens e
    exact simple h .minus
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '<' :: ys := Control.Path.symbol h.toTail.toTokens e
    exact lt h
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '=' :: ys := Control.Path.symbol h.toTail.toTokens e
    exact eq h
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '>' :: ys := Control.Path.symbol h.toTail.toTokens e
    exact gt h
  · exact compressed h e

/-! The machine compares priority bytes in the opposite order to the
parser's precedence levels. Both reserve a place for unary signs. -/

variable {ch top : UInt8}

theorem ordered {i j : Nat} (a : 31 ≤ i ∧ i < 39) (b : 31 ≤ j ∧ j < 39) :
    precedence i < precedence j ↔ j < i := by
  unfold precedence
  split <;> split <;> omega

theorem widen_nat (b : UInt8) : (CPU.widen b).toNat = b.toNat := by simp [CPU.widen]

theorem present (h : priority ch = CPU.widen (level op)) : priority ch ≠ 39 := by
  have lt := range op
  rw [h,ne_eq,←BitVec.toNat_inj,widen_nat]
  change (level op).toNat ≠ 39;omega

theorem above (h : priority ch = CPU.widen (level op)) (le : 8 ≤ rank op) :
    ch = 94 := by
  have := range op
  have eq : level op = 31 := by
    unfold rank precedence at le
    rw [←UInt8.toNat_inj]
    change (level op).toNat = 31
    split at le <;> omega
  rw [eq] at h
  exact (by decide +kernel : ∀ c : UInt8, priority c = CPU.widen 31 → c = 94) ch h

theorem stronger (h : priority ch = CPU.widen (level op))
    (tag : 31 ≤ top.toNat ∧ top.toNat < 39) (le : precedence top.toNat + 1 ≤ rank op) :
    Incoming.next ch (CPU.widen top) = textpc%L.priority_8 := by
  have lt := (ordered tag (range op)).mp le
  have no : ¬CPU.widen top ≤ priority ch := by
    rw [h,BitVec.le_def,widen_nat,widen_nat]
    omega
  rw [Incoming.next,ite_eq_right (present h),ite_eq_right no]

theorem weaker {ch : UInt8} (tag : 31 ≤ top.toNat ∧ top.toNat < 39)
    (endPos : priority ch = 39 ∨ precedence (priority ch).toNat < precedence top.toNat + 1) :
    Incoming.next ch (CPU.widen top) = textpc%L.sumReduce := by
  have lo : ¬39 ≤ CPU.widen top := by
    rw [BitVec.le_def,widen_nat]
    exact Nat.not_le.mpr tag.2
  rw [Incoming.next]
  by_cases idle : priority ch = 39
  · rw [ite_eq_left idle,ite_eq_right lo]
  have entry : ∀ c : UInt8, priority c ≠ 39 → 31 ≤ (priority c).toNat ∧ (priority c).toNat < 39 :=
    by decide +kernel
  have enough : CPU.widen top ≤ priority ch := by
    rw [BitVec.le_def,widen_nat]
    have := ordered tag (entry ch idle)
    have := endPos.resolve_left idle
    omega
  rw [ite_eq_right idle,ite_eq_left enough]

end Binary
end GWBasic.Proofs.Text.Expression
