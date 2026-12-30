import GWBasic.Proofs.Text.Files.Read
import GWBasic.Spec.Files

namespace GWBasic.Proofs.Text.Files.Parser

open Core Interactive AArch64
open Kraken.AArch64 (MachineData MachineState StatusFlags)
open Core.ProgramFile (Command)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags}

def char (b : UInt8) := Char.ofNat b.toNat
def blanks (xs : List Char) := xs.dropWhile (· == ' ')
def wordAt (xs : List UInt8) := (String.ofList ((xs.map char).take 4)).toUpper

theorem blank_byte : ∀ b : UInt8, char b = ' ' ↔ b = 32 := by decide +kernel
theorem quote_byte : ∀ b : UInt8, char b = '"' ↔ b = 34 := by decide +kernel
theorem comma_byte : ∀ b : UInt8, char b = ',' ↔ b = 44 := by decide +kernel

theorem map_blanks (xs : List UInt8) : blanks (xs.map char) = (skip xs).map char := by
  have test : (fun c : Char => c == ' ') ∘ char = (fun b => b == 32) := by
    funext b
    apply Bool.eq_iff_iff.mpr
    simp [blank_byte]
  rw [blanks,List.dropWhile_map,test]
  rfl

theorem map_name (xs : List UInt8) :
    (xs.map char).takeWhile (· != '"') = (nameBytes xs).map char := by
  have test : (fun c : Char => c != '"') ∘ char = (fun b => b != 34) := by
    funext b
    apply Bool.eq_iff_iff.mpr
    simp [quote_byte]
  rw [List.takeWhile_map,test]
  rfl

theorem letterA : ∀ b : UInt8, (char b).toUpper = 'A' ↔ lower b = 97 := by decide +kernel
private theorem letterL : ∀ b : UInt8, (char b).toUpper = 'L' ↔ lower b = 108 := by decide +kernel
private theorem letterO : ∀ b : UInt8, (char b).toUpper = 'O' ↔ lower b = 111 := by decide +kernel
private theorem letterD : ∀ b : UInt8, (char b).toUpper = 'D' ↔ lower b = 100 := by decide +kernel
private theorem letterS : ∀ b : UInt8, (char b).toUpper = 'S' ↔ lower b = 115 := by decide +kernel
private theorem letterV : ∀ b : UInt8, (char b).toUpper = 'V' ↔ lower b = 118 := by decide +kernel
private theorem letterE : ∀ b : UInt8, (char b).toUpper = 'E' ↔ lower b = 101 := by decide +kernel

theorem load_eq (xs : List UInt8) : wordAt xs = "LOAD" ↔ loadWord xs = true := by
  rw [← String.toList_inj,wordAt,String.toUpper,String.toList_map,String.toList_ofList]
  rw [show "LOAD".toList = ['L','O','A','D'] by rfl]
  rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,xs⟩⟩⟩⟩ <;>
    simp [loadWord,letter,List.take_succ_cons,letterL,letterO,letterA,letterD,
      show lower 0 = 32 from rfl,and_assoc]

theorem save_eq (xs : List UInt8) : wordAt xs = "SAVE" ↔ saveWord xs = true := by
  rw [← String.toList_inj,wordAt,String.toUpper,String.toList_map,String.toList_ofList]
  rw [show "SAVE".toList = ['S','A','V','E'] by rfl]
  rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,xs⟩⟩⟩⟩ <;>
    simp [saveWord,letter,List.take_succ_cons,letterS,letterA,letterV,letterE,
      show lower 0 = 32 from rfl,and_assoc]

end GWBasic.Proofs.Text.Files.Parser
