import GWBasic.Proofs.Interactive.WordSpec

/-! Look ahead after a conditional line target, without advancing X2.
ELSE also emits an implicit colon before the keyword byte. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

both_images
namespace Names

open GWBasic.Core GWBasic.AArch64
open Reader (chars)

verify_pc L.scanPlain .. L.scanPlain_4
verify_pc L.scanElse .. L.destinationSpace_36

variable {w : Environment} {n i gas reserve : Nat} {xs out : List UInt8}
  {target : Bool} {s : CPU.State}

private def tests : List Test.Case :=
  [⟨.lt, 48, pc%L.scanPlain⟩, ⟨.lt, 58, pc%L.scanTarget⟩]

private theorem checks : Test.Chain .X1 pc%L.destinationSpace_36 pc%L.destinationSpace_20 tests := by
  scan_chain L.destinationSpace_20 to L.destinationSpace_36

private theorem numeric : ∀ b : UInt8,
    Test.select pc%L.destinationSpace_36 (CPU.widen b) tests =
    if (char b).isDigit then pc%L.scanTarget else
    if b.toNat < 48 then pc%L.scanPlain else pc%L.destinationSpace_36 := by
  decide +kernel

private theorem classify (h : Tape w n i xs out target s) (b : UInt8)
    (val : s.get .X1 = CPU.widen b) (enough : reserve + 7 ≤ gas) :
    Reached w n xs out (char b).isDigit pc%L.scan reserve
      (exec gas pc%L.destinationSpace_20 s) := by
  obtain ⟨k, rfl⟩ := splitGas gas 4
  obtain ⟨g, t, lo, fr, run⟩ := checks.run s k
  have work := h.keep fr.mem (fun r _ => fr.reg r (by simp))
  change exec (k+4) _ s = _ at run
  rw [val, numeric] at run
  rw [run]
  cases (char b).isDigit
  · obtain ⟨j, rfl⟩ := splitGas g 3
    rw [ite_eq_right (by decide)]
    split
    · rw [more (step%L.scanPlain _), more (step%L.scanPlain_4 _)]
      exact ⟨_, j+1, _, work.setMode false, by omega, rfl⟩
    · rw [more (step%L.destinationSpace_36 _), more (step%L.scanPlain _),
        more (step%L.scanPlain_4 _)]
      exact ⟨_, j, _, work.setMode false, by omega, rfl⟩
  · obtain ⟨j, rfl⟩ := splitGas g 1
    rw [ite_eq_left rfl, more (step%L.scanTarget _)]
    exact ⟨_, j, _, work.setMode true, by omega, rfl⟩

private theorem look {j} (rest : List UInt8) (h : Tape w n i xs out target s)
    (buf : bytesAt s j (rest ++ [0])) (fits : j + rest.length < 65536)
    (pos : s.get .X20 = .ofNat 64 j) (enough : reserve + 12 + rest.length * 5 ≤ gas) :
    Reached w n xs out (destination rest) pc%L.scan reserve
      (exec gas pc%L.destinationSpace s) := by
  generalize len : rest.length = count
  induction count using Nat.strongRecOn generalizing rest s j gas with
  | ind count ih =>
    subst count
    obtain ⟨k, rfl⟩ := splitGas gas 5
    let a := BitVec.ofNat 64 j
    let b := rest.headD 0
    let t := (((s.put .X27 a).put .X1 (CPU.widen b)).put .X20 (a + 1))
    let u := compared t .X1 32
    have read : s.read a = b := by
      unfold b
      cases rest <;> exact (bytesAt.cons.mp buf).1
    have work : Tape w n i xs out target u :=
      (((h.put .X27 a).put .X1 _).put .X20 _).cmp .X1 _
    have val : u.get .X1 = CPU.widen b := by simp [u, t, get_compared, get_put]
    have eq : u.equal = true ↔ b = 32 := by
      change (u.get .X1 == CPU.widen 32) = true ↔ _
      rw [val, beq_iff_eq, byte_eq]
    have run : exec (k+5) pc%L.destinationSpace s =
        exec k (if u.equal then pc%L.destinationSpace else pc%L.destinationSpace_20) u := by
      rw [more (step%L.destinationSpace _), more (step%L.destinationSpace_4 _), get_put,
        ite_eq_left rfl, read_put, pos, small_mask (show j < 65536 by omega), read,
        more (step%L.destinationSpace_8 _), get_put, ite_eq_right (by decide), get_put,
        ite_eq_right (by decide), pos, more (step%L.destinationSpace_12 _),
        more (step%L.destinationSpace_16 _)]
    rw [run]
    by_cases space : b = 32
    · rw [ite_eq_left (eq.mpr space)]
      cases rest with
      | nil => exact False.elim ((by decide : (0 : UInt8) ≠ 32) space)
      | cons c tail =>
        change c = 32 at space
        subst c
        simp only [List.length_cons] at fits enough
        have next : u.get .X20 = .ofNat 64 (j + 1) := by
          simp [u, t, a, get_compared, get_put, BitVec.ofNat_add]
        exact ih tail.length (by simp) tail work ((bytesAt.cons.mp buf).2.same rfl) (by omega) next (by omega) rfl
    · rw [ite_eq_right (mt eq.mp space)]
      have digit : destination rest = (char b).isDigit := by
        unfold b destination
        cases rest with
        | nil => rfl
        | cons c tail =>
          change c ≠ 32 at space
          change ((char c :: chars tail).dropWhile (· == ' ')).head?.any _ = _
          rw [List.dropWhile_cons, show (char c == ' ') = (c == 32) from char_is c 32,
            ite_eq_right (mt beq_iff_eq.mp space)]
          rfl
      rw [digit]
      exact classify work b val (by omega)

theorem destination_correct (h : Tape w n i xs out target s)
    (enough : reserve + allowance xs + 1590 ≤ gas) :
    Reached w n xs out (destination xs) pc%L.scan (reserve + allowance xs)
      (exec gas pc%L.scanDestination s) := by
  obtain ⟨k, rfl⟩ := splitGas gas 1
  have := h.bound
  unfold capacity at this
  rw [more (step%L.scanDestination _)]
  exact look xs (h.put .X20 _) (h.input.same rfl) (by omega)
    (by rw [get_put, ite_eq_left rfl, h.source]) (by omega)

private def insertElse (s : CPU.State) :=
  let a := mask (s.get .X14)
  let b := mask (s.get .X3)
  (((((s.put .X0 58).put .X27 a).write a 58).put .X27 b).write b 161).put .X3 (s.get .X3 + 1)

theorem else_byte : keywordByte .otherwise = 161 := by decide +kernel

private theorem insert_run (val : s.get .X1 = CPU.widen 161) (k : Nat) :
    exec (k+6) pc%L.scanElse s = exec k pc%L.scanDestination (insertElse s) := by
  rw [more (step%L.scanElse _), more (step%L.scanElse_4 _), get_put, ite_eq_right (by decide),
    more (step%L.scanElse_8 _), get_put, ite_eq_left rfl, get_put, ite_eq_right (by decide),
    get_put, ite_eq_left rfl, show CPU.byte 58 = 58 from rfl]
  let a := mask (s.get .X14)
  let t := ((s.put .X0 58).put .X27 a).write a 58
  have src : t.get .X3 = s.get .X3 := by simp [t, get_write, get_put]
  have tag : t.get .X1 = CPU.widen 161 := by simp [t, get_write, get_put, val]
  change exec (k+3) pc%L.scanElse_12 t = _
  rw [more (step%L.scanElse_12 _), src,
    more (step%L.scanElse_16 _), get_put, ite_eq_left rfl, get_put,
    ite_eq_right (by decide), tag, byte_widen, more (step%L.scanElse_20 _),
    get_write, get_put, ite_eq_right (by decide), src]
  rfl

private theorem insert_mem (dest : s.get .X3 = .ofNat 64 (61440 + (out ++ [(161 : UInt8)]).length))
    (pos : s.get .X14 = .ofNat 64 (61440 + out.length)) (a : 61440 + out.length < 65536)
    (room : 61440 + (out ++ [(161 : UInt8)]).length < 65536) :
    (insertElse s).mem =
      ((s.write (.ofNat 64 (61440 + out.length)) 58).write
        (.ofNat 64 (61440 + (out ++ [(58 : UInt8)]).length)) 161).mem := by
  unfold insertElse
  rw [dest, pos, small_mask a, small_mask room]
  simp only [List.length_append, List.length_singleton]
  rfl

private theorem keepTape {t : CPU.State}
    (h : Tape w n i xs (out ++ [161]) target s)
    (cap : out.length + 4 + 9 * xs.length ≤ 4095)
    (mem : t.mem = ((s.write (.ofNat 64 (61440 + out.length)) 58).write
      (.ofNat 64 (61440 + (out ++ [(58 : UInt8)]).length)) 161).mem)
    (keep : ∀ r ∈ [Kraken.AArch64.XReg.X9, .X11, .X24, .X13, .X7, .X2, .X12],
      t.get r = s.get r)
    (next : t.get .X3 = .ofNat 64 (61440 + (out ++ [58, 161]).length)) :
    Tape w n i xs (out ++ [58, 161]) target t := by
  have bound := h.bound
  unfold capacity at bound
  have a : 61440 + out.length < 65536 := by omega
  have b : 61440 + (out ++ [(58 : UInt8)]).length < 65536 := by simp; omega
  have work := (h.stored.scratch a (.inr (by omega)) 58).scratch b (.inr (by omega)) 161
  have limit := (keep .X11 (by decide)).trans h.limit
  have work' : Stored w.work t := transfer work mem (keep _ (by decide)) limit
  refine ⟨⟨work',limit,(keep _ (by decide)).trans h.direct,(keep _ (by decide)).trans h.column,
    (keep _ (by decide)).trans h.number,
    ((h.protectedBytes.write (b := 58) (Nat.le_trans w.low (by decide)) a (.inr (by have := w.low; omega))).write
      (b := 161) (Nat.le_trans w.low (by decide)) b (.inr (by have := w.low; omega))).same mem, h.notVal⟩, h.legal, h.bound, ?_, ?_, ?_,
    (keep _ (by decide)).trans h.source, next, (keep _ (by decide)).trans h.flag⟩
  · simp only [List.length_append,List.length_cons,List.length_nil]; omega
  · exact ((h.input.write (by simp; omega) a (.inr (by simp; omega))).write
      (by simp; omega) b (.inr (by simp; omega))).same mem
  · have staged := ((bytesAt.append.mp h.staged).1.push a 58).push b 161
    rw [List.append_assoc, List.singleton_append] at staged
    exact staged.same mem

private theorem insert_keep (s : CPU.State) :
    ∀ r ∈ [Kraken.AArch64.XReg.X9, .X11, .X24, .X13, .X7, .X2, .X12],
      (insertElse s).get r = s.get r := by
  intro r hr
  have ne0 : Kraken.AArch64.XReg.X0 ≠ r := by rintro rfl; revert hr; decide
  have ne3 : Kraken.AArch64.XReg.X3 ≠ r := by rintro rfl; revert hr; decide
  have ne27 : Kraken.AArch64.XReg.X27 ≠ r := by rintro rfl; revert hr; decide
  unfold insertElse
  rw [get_put, ite_eq_right ne3, get_write, get_put, ite_eq_right ne27, get_write,
    get_put, ite_eq_right ne27, get_put, ite_eq_right ne0]

private theorem insert_next (dest : s.get .X3 = .ofNat 64 (61440 + (out ++ [(161 : UInt8)]).length)) :
    (insertElse s).get .X3 = .ofNat 64 (61440 + (out ++ [(58 : UInt8), 161]).length) := by
  unfold insertElse
  rw [get_put, ite_eq_left rfl, dest]
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [show 61440 + (out.length + (0+1+1)) = 61440 + (out.length + (0+1)) + 1 by omega,
    BitVec.ofNat_add (x := 61440 + (out.length + (0+1)))]
  rfl

private theorem inserted (h : Tape w n i xs (out ++ [161]) target s)
    (pos : s.get .X14 = .ofNat 64 (61440 + out.length))
    (cap : out.length + 4 + 9 * xs.length ≤ 4095) :
    Tape w n i xs (out ++ [58, 161]) target (insertElse s) := by
  have room : 61440 + out.length < 65536 := by
    have := h.room
    rw [List.length_append, List.length_singleton] at this
    omega
  exact keepTape h cap (insert_mem h.dest pos room h.room) (insert_keep s) (insert_next h.dest)

theorem else_correct (h : Tape w n i xs (out ++ [keywordByte .otherwise]) target s)
    (pos : s.get .X14 = .ofNat 64 (61440 + out.length))
    (val : s.get .X1 = CPU.widen (keywordByte .otherwise))
    (cap : out.length + (spelling .otherwise).length + 9 * xs.length ≤ 4095)
    (enough : reserve + allowance xs + 1597 ≤ gas) :
    Reached w n xs (out ++ [58, 161]) (destination xs) pc%L.scan (reserve + allowance xs)
      (exec gas pc%L.scanElse s) := by
  rw [else_byte] at val h
  obtain ⟨k, rfl⟩ := splitGas gas 6
  rw [insert_run val]
  have len : (spelling .otherwise).length = 4 := by decide +kernel
  rw [len] at cap
  exact destination_correct (inserted h pos cap) (by omega)

end Names
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
