import GWBasic.Proofs.Interactive.Store.Locate

/-! Composition for numbered submissions. Search and shifting share
one bound proportional to the byte size of the original listing. -/

namespace GWBasic.Proofs.Interactive.Entry.Store

both_images

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Line)

verify_pc L.locateEdit_16
verify_pc L.pastOther_8 .. L.insert_4

variable {s : CPU.State} {i gas : Nat} {pre post : List Line} {l old : Line} {w : Spec.Workspace}

private theorem found (h : Target w pre (old :: post) l i s)
    (small : l.number ≤ 65529) (ok : Source old.body)
    (budget : 21008 + 11 * (records (old :: post)).length ≤ gas) :
    EditResult w s (resized pre post l) (exec gas pc%L.locateEdit_16 s) := by
  have length : (records (old :: post)).length = (record old).length + (records post).length :=
    List.length_append
  have bound := h.old
  rw [length, record_length] at bound budget
  have le := h.start_le
  obtain ⟨k, rfl⟩ := splitGas gas 1
  let a := s.put .X2 (s.get .X2+2)
  have init : Frame s a [.X2, .X20, .X27] := Frame.refl.put (by decide)
  have idx : a.get .X2 = .ofNat 64 (i+2) := by
    unfold a
    rw [get_put, ite_eq_left rfl, h.src, BitVec.ofNat_add]; rfl
  have tail : bytesAt s i (record old ++ records post) := h.tail
  obtain ⟨line, rest⟩ := bytesAt.append.mp tail
  rw [record, List.append_assoc, bytesAt.append] at line
  obtain ⟨g, t, lo, skip, frame, last⟩ := pastOldLine.run (source_ok ok) k
    (21007 + 8*(records post).length) (by change _ + 11 * (body old).length ≤ _; omega)
    (by change _ + (body old).length < _; omega) idx (line.2.same init.mem)
  obtain ⟨m, rfl⟩ := splitGas g 1
  have run : exec (k+1) pc%L.locateEdit_16 s = exec m pc%L.resize t :=
    (more (step%L.locateEdit_16 _)).trans (skip.trans (more (step%L.pastOther_8 t)))
  have fr := init.trans frame
  have size : i + 2 + (old.body.flatMap tokenBytes).length + 1 = i + (record old).length := by
    rw [record_length]; unfold body; omega
  rw [size] at last
  have target : Target w pre post l (i + (record old).length) t := by
    refine ⟨keepStage h.toStaged fr, ?_, by omega,
      (fr.reg _ (by decide)).trans h.dest, (fr.reg _ (by decide)).trans h.len,
      last, ?_, h.front.same fr.mem, rest.same fr.mem⟩
    · rw [record_length]; omega
    · rw [fr.reg _ (by decide), h.endPtr, length, Nat.add_assoc]
  rw [run]
  exact .before fr.mem (resize target small (by omega))

private theorem insert (h : Target w pre post l i s) (small : l.number ≤ 65529)
    (budget : 21008 + 11*(records post).length ≤ gas) :
    EditResult w s (if emptyLine l then .error .undefinedLine else resized pre post l) (exec gas pc%L.insert s) := by
  obtain ⟨k, rfl⟩ := splitGas gas 2
  have size := h.size
  change (body l).length ≤ 2295 at size
  have smallLen : (added l).length < 2^64 := by rw [added_length]; split <;> omega
  have eq : (compared s .X6 0).equal = true ↔ emptyLine l := by
    rw [compared_eq, beq_iff_eq, h.len, ← added_zero]
    exact ofNat_eq smallLen (by decide : 0 < 2^64)
  store_pc L.insert .. L.insert_4
  by_cases erase : emptyLine l
  · rw [ite_eq_left erase, ite_eq_left (eq.mpr erase)]
    exact .missing (t := compared s .X6 0)
      (h.toContext.keep rfl (fun _ _ => rfl)) rfl (by omega)
  · rw [ite_eq_right erase, ite_eq_right (mt eq.mp erase)]
    have target : Target w pre post l i (compared s .X6 0) :=
      ⟨keepStage h.toStaged (Frame.cmp (rs := []) Frame.refl), h.old, h.start_le, h.dest,
        h.len, h.src, h.endPtr, h.front, h.tail⟩
    exact .before (t := compared s .X6 0) rfl (resize target small (by omega))

theorem edit_spec (small : l.number ≤ 65529) (w : Spec.Workspace) :
    w.edit l = if l.number = first (right w l) then resized (left w l) (right w l).tail l
      else if emptyLine l then .error .undefinedLine else resized (left w l) (right w l) l := by
  have same : (right w l).head?.any (·.number == l.number) = true ↔ l.number = first (right w l) := by
    cases right w l with
    | nil => simp [first]; omega
    | cons hd tl => simp [first]; exact eq_comm
  have code (ls : List Line) : (records ls).length = Spec.used ls := program_size _
  have byUsed (p q : List Line) : resized p q l =
      if Spec.used (updated p q l) > 60300 then .error .memory
      else .ok { lines := updated p q l, current := l.number } := by rw [resized, code]
  have capacity : programCapacity.toNat = 60300 := rfl
  have drop : w.lines.drop (left w l).length = right w l := drop_before _ _
  unfold Spec.Workspace.edit
  change (show Except Spec.Diagnostic Spec.Workspace from do
    let replace := (w.lines.drop (left w l).length).head?.any (fun x : Line => x.number == l.number)
    if emptyLine l && !replace then throw Spec.Diagnostic.undefinedLine
    let rest := if replace then (w.lines.drop (left w l).length).tail else w.lines.drop (left w l).length
    let lines := left w l ++ if emptyLine l then rest else l :: rest
    if Spec.used lines > programCapacity.toNat then throw Spec.Diagnostic.memory
    return { lines, current := l.number }) = _
  rw [drop]
  by_cases hit : l.number = first (right w l)
  · have eq := same.mpr hit
    rw [eq, ite_eq_left hit]
    cases erase : emptyLine l <;>
      simp [erase, byUsed, updated, addition, capacity, List.append_assoc] <;>
      first | rfl | split <;> rfl
  · have eq := Bool.eq_false_iff.mpr (mt same.mp hit)
    rw [eq, ite_eq_right hit]
    cases erase : emptyLine l <;>
      simp [erase, byUsed, updated, addition, capacity, List.append_assoc] <;>
      first | rfl | split <;> rfl

theorem edit_result (ok : Listing w.lines) (small : l.number ≤ 65529) (src : Source l.body)
    (h : Scan.Ready w l.number (body l) s) (enough : Scan.remaining ≤ gas) :
    EditResult w s (w.edit l) (exec gas pc%L.edit s) := by
  have bound := h.stored.capacity
  rw [← program_size, ← split_lines w.lines l.number, List.flatMap_append, List.length_append] at bound
  change (records (left w l)).length + (records (right w l)).length ≤ 60300 at bound
  have cost : 21008 + 21 + 11*60300 ≤ Scan.remaining := by decide
  obtain ⟨g, a, lo, mem, run, h'⟩ := locate (gas := gas) (reserve := 21008+11*(records (right w l)).length)
    ok small src h (by omega)
  rw [edit_spec small, run]
  apply EditResult.before mem
  split
  · rename_i hit
    have rightOK : Listing (right w l) := ok.sub (List.dropWhile_subset _)
    generalize right w l = post at *
    cases post with
    | nil => change l.number = 65535 at hit; omega
    | cons old post => exact found h' small (rightOK.source old (by simp)) lo
  · exact insert h' small lo

end_images

variable {w : Spec.Workspace} {l : Line} {s : CPU.State} {gas : Nat}

theorem edit (ok : Listing w.lines) (small : l.number ≤ 65529) (src : Source l.body)
    (h : Scan.Ready w l.number (body l) s) (enough : Scan.remaining ≤ gas) :
    Outcome w (w.edit l) (exec gas pc%L.edit s) := by
  exact (edit_result ok small src h enough).finish

end GWBasic.Proofs.Interactive.Entry.Store
