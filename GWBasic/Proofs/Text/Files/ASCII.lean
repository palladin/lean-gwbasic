import GWBasic.Proofs.Text.Files.Tabs
import GWBasic.Proofs.Text.Files.Edit
import GWBasic.Proofs.Interactive.Display.Check

namespace GWBasic.Proofs.Text.Files

open Core Interactive AArch64
open Kraken.AArch64 (MachineState)

open Interactive.Entry (encoded encoded_append)

private theorem ascii (cs : List Char)
    (test : cs.all (fun c => ' ' ≤ c && c ≤ '~') = true) :
    let bytes := encoded (String.ofList cs)
    (bytes.map (Char.ofNat ·.toNat) = cs) ∧ Interactive.Entry.Display.Printable bytes := by
  induction cs with
  | nil => exact ⟨rfl, by change Interactive.Entry.Display.Printable []; simp [Interactive.Entry.Display.Printable]⟩
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at test
    have low : 32 ≤ c.toNat := test.1.1
    have high : c.toNat ≤ 126 := test.1.2
    have eq : c.toNat.toUInt8.toNat = c.toNat := by change c.toNat % 256 = _; omega
    obtain ⟨read, rest⟩ := ih test.2
    dsimp only
    rw [String.ofList_cons, encoded_append, Interactive.Entry.Display.singleton high, List.singleton_append]
    refine ⟨by rw [List.map_cons, read, eq, Char.ofNat_toNat], ?_⟩
    intro b mem
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [eq]; exact ⟨low, high⟩
    · exact rest b tail

def normalize (raw : String) := (raw.takeWhile (· != '\x00')).copy.replace "\t" " "

theorem record {raw : String} {c : Char} (size : ¬ raw.utf8ByteSize > capacity)
    (test : (normalize raw).toList.all (fun c => ' ' ≤ c && c ≤ '~') = true)
    (first : ((normalize raw).toList.dropWhile (· == ' ')).head? = some c)
    (digit : c.isDigit = true) :
    Row (normalize raw).toUTF8.data.toList := by
  have chars := ascii _ test
  rw [String.ofList_toList] at chars
  refine ⟨⟨?_, chars.2⟩, ?_⟩
  · rw [Array.length_toList]
    change (normalize raw).utf8ByteSize ≤ capacity
    rw [normalize, tabs_size]
    have eq := congrArg String.utf8ByteSize
      (String.takeWhile_append_dropWhile (s := raw) (pat := fun c => c != '\x00'))
    rw [String.utf8ByteSize_append] at eq
    omega
  · unfold encoded at chars
    rw [chars.1]
    exact ⟨c, _, List.head?_eq_some_iff.mp first |>.choose_spec, digit⟩

end GWBasic.Proofs.Text.Files
