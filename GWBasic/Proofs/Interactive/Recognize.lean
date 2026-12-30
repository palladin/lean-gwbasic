import GWBasic.Proofs.Interactive.CompareName
import GWBasic.Proofs.Interactive.Radix

/-! A successful keyword match replaces the spelling with its single
token byte. The negative case preserves the whole uppercase name. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

both_images
namespace Names

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Reader (chars tokens)

variable {w : Environment} {n i gas : Nat} {xs out name : List UInt8}
  {target : Bool} {s : CPU.State}

theorem substitute (h : Tape w n i xs (out ++ name) target s)
    (start : s.get .X14 = .ofNat 64 (61440 + out.length)) (nonempty : 1 ≤ name.length) (b : UInt8) :
    Tape w n i xs (out ++ [b]) target (substituted s b) := by
  let t := substituted s b
  have room : 61440 + out.length < 65536 := by have bound := h.room; rw [List.length_append] at bound; omega
  have limit : t.get .X11 = .ofNat 64 (1024 + Spec.used w.work.lines) := by
    simp [t, substituted, get_put, get_write, h.limit]
  have work := h.stored.scratch room (.inr (by omega)) b
  have mem : t.mem = (s.write (.ofNat 64 (61440 + out.length)) b).mem := by
    unfold t substituted; rw [start, small_mask room]; rfl
  have len := h.bound
  unfold capacity at len
  have space := h.space
  rw [List.length_append] at space
  refine ⟨⟨transfer work mem ?_ limit, limit, ?_, ?_, ?_,
    (h.protectedBytes.write (b := b) (Nat.le_trans w.low (by decide)) room (.inr (by have := w.low; omega))).same mem, h.notVal⟩,
    h.legal, h.bound, by simp only [List.length_append, List.length_singleton]; omega,
    (h.input.write (by simp; omega) room (.inr (by simp; omega))).same mem,
    ((bytesAt.append.mp h.staged).1.push room b).same mem, ?_, ?_, ?_⟩
  all_goals simp [substituted, get_put, get_write, start, h.direct, h.column, h.number,
    h.source, h.flag]
  rw [← Nat.add_assoc, BitVec.ofNat_add (x := 61440 + out.length)]

/-- Use the independent keyword spellings as the search keys. -/
def lookup (name : List UInt8) (ks : List Spec.Keyword) :=
  ks.find? (fun k => name == spelling k)

private theorem spell_ok (k : Spec.Keyword) : chars (spelling k) = k.spelling.toList := by
  cases k <;> decide +kernel

theorem lookup_spec (name : List UInt8) :
    lookup name Spec.Keyword.all = Spec.Keyword.read (String.ofList (chars name)) := by
  have test : (fun k => name == spelling k) =
      fun k : Spec.Keyword => k.spelling == String.ofList (chars name) := by
    funext k
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, beq_iff_eq]
    constructor
    · rintro rfl; rw [spell_ok, String.ofList_toList]
    · intro eq
      apply Radix.chars_injective
      rw [spell_ok, eq, String.toList_ofList]
  rw [lookup, test]; rfl

variable {α : Type}

def Recognized (stop : Int64) (key : α → List UInt8) (byte : α → UInt8) (dest : α → Int64) (w : Environment) (n i : Nat) (xs out name : List UInt8)
    (target : Bool) (reserve : Nat) (run : Outcome) : Option α → Prop
  | none => ∃ g t, reserve ≤ g ∧ Candidate w n i xs out name target t ∧ run = exec g stop t
  | some k => ∃ g t, Tape w n i xs (out ++ [byte k]) target t ∧
      t.get .X14 = .ofNat 64 (61440 + out.length) ∧ t.get .X1 = CPU.widen (byte k) ∧
      out.length + (key k).length + 9 * xs.length ≤ 4095 ∧
      reserve ≤ g ∧ run = exec g (dest k) t

theorem Checks.run {pc ks stop} {key : α → List UInt8} {byte : α → UInt8} {dest : α → Int64}
    (code : Checks stop key byte dest pc ks) (len : ∀ k ∈ ks, 1 ≤ (key k).length ∧ (key k).length ≤ 6)
    (h : Candidate w n i xs out name target s)
    (gas : Nat) : Recognized stop key byte dest w n i xs out name target gas (exec (gas + ks.length * 38) pc s)
      (ks.find? (fun k => name == key k)) := by
  induction code generalizing s gas with
  | done => exact ⟨gas, s, Nat.le_refl _, h, rfl⟩
  | @cons pc hit miss k ks check replace _ ih =>
    have length := len k (by simp)
    obtain ⟨a, enough, eq⟩ : ∃ a, gas + ks.length * 38 + 5 ≤ a ∧
        gas + (k :: ks).length * 38 = a + (key k).length * 5 + 3 :=
      ⟨gas + ks.length * 38 + (35 - (key k).length * 5), by omega, by rw [List.length_cons]; omega⟩
    obtain ⟨g, t, spare, ready, run⟩ := check.run h (by omega) a
    rw [eq, run, List.find?_cons]
    by_cases same : name = key k
    · rw [ite_eq_left same, beq_iff_eq.mpr same]
      obtain ⟨f, rfl⟩ := splitGas g 5
      rw [replace]
      refine ⟨f, _, substitute ready.toTape ready.start (by rw [same]; exact length.1) _, ?_, ?_, ?_, by omega, rfl⟩
      · simp [substituted, get_put, get_write, ready.start]
      · simp [substituted, get_put, get_write]
      · simpa only [List.length_append, same] using ready.space
    · rw [ite_eq_right same, beq_eq_false_iff_ne.mpr same]
      obtain ⟨f, rfl⟩ : ∃ f, g = f + ks.length * 38 := ⟨g - ks.length * 38, by omega⟩
      have tail := ih (fun q hq => len q (List.mem_cons_of_mem k hq)) ready f
      dsimp only
      generalize ks.find? (fun k => name == key k) = selected at tail ⊢
      cases selected
      · obtain ⟨q, v, room, work, go⟩ := tail
        exact ⟨q, v, by omega, work, go⟩
      · obtain ⟨q, v, work, start, val, cap, room, go⟩ := tail
        exact ⟨q, v, work, start, val, cap, by omega, go⟩

abbrev Result := Recognized pc%L.scan_after_MOD spelling keywordByte afterKeyword

theorem recognize (h : Candidate w n i xs out name target s) (gas : Nat) :
    Result w n i xs out name target gas (exec (gas + 1026) pc%L.matchKeyword_4 s)
      (Spec.Keyword.read (String.ofList (chars name))) := by
  rw [← lookup_spec]
  exact table.run (by intro k _; cases k <;> decide +kernel) h gas

end Names
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
