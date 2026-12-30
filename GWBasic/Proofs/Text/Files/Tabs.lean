import GWBasic.Core.Batch

namespace GWBasic.Proofs.Text.Files

open String.Slice.Pattern String.Slice.Pattern.Model

private def tabs {s : String.Slice} : String → SearchStep s → String
  | sofar, .matched .. => sofar ++ String.ToSlice.toSlice " "
  | sofar, .rejected start stop => sofar ++ s.slice! start stop

private theorem tab_size {s : String.Slice} {p : s.Pos} {l : List (SearchStep s)}
    (valid : IsValidSearchFrom "\t" p l) (acc : String)
    (size : acc.utf8ByteSize = p.offset.byteIdx) :
    (l.foldl tabs acc).utf8ByteSize = s.utf8ByteSize := by
  induction valid generalizing acc with
  | endPos => exact size
  | matched h _ ih =>
    have off := ForwardStringSearcher.offset_of_isLongestMatchAt (by decide) h
    apply ih
    rw [tabs, String.appendSlice_eq, String.utf8ByteSize_append, size, off]
    rfl
  | @mismatched _ a b lt _ _ ih =>
    apply ih
    rw [tabs, String.appendSlice_eq, String.utf8ByteSize_append, size,
      ← String.Slice.slice_eq_slice! (h := Std.le_of_lt lt),
      String.Slice.utf8ByteSize_copy, String.Slice.utf8ByteSize_slice, String.Pos.Raw.byteDistance_eq]
    change a.offset.byteIdx < b.offset.byteIdx at lt
    omega

/-- Each tab contributes the same number of bytes as its replacement,
even if a run of nonmatching characters is copied in one search step. -/
theorem tabs_size (s : String) : (s.replace "\t" " ").utf8ByteSize = s.utf8ByteSize := by
  have valid := (ForwardStringSearcher.lawfulToForwardSearcherModel
    (pat := "\t") (by decide)).isValidSearchFrom_toList s.toSlice
  have h := tab_size valid "" rfl
  rw [Std.Iter.foldl_toList] at h
  unfold String.replace String.Slice.replace
  exact h

end GWBasic.Proofs.Text.Files
