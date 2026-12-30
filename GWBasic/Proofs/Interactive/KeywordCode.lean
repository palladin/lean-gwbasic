import GWBasic.Proofs.Interactive.Word
import GWBasic.Proofs.Interactive.KeywordSteps

/-! The structural facts about the unrolled keyword table. Each
failed comparison jumps to the following entry. Only the successful
path overwrites the first character and contracts the output. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

both_images
namespace Names

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

def spelling (k : Spec.Keyword) := k.spelling.toList.map (·.toNat.toUInt8)

def afterKeyword (k : Spec.Keyword) : Int64 :=
  match k with
  | .rem => pc%L.literalTail
  | .data => pc%L.dataFields
  | .otherwise => pc%L.scanElse
  | .goSub | .returnSub | .thenDo => pc%L.scanDestination
  | _ => if k.expectsLine then pc%L.scanTarget else pc%L.scanPlain

def peek20 (s : CPU.State) (b : UInt8) :=
  let p := mask (s.get .X20)
  compared ((s.put .X27 p).put .X1 (CPU.widen (s.read p))) .X1 (CPU.widen b)

inductive Letters (no : Int64) : Int64 → Int64 → List UInt8 → Prop where
  | done {pc} : Letters no pc pc []
  | cons {pc advance next stop b bs}
      (check : ∀ gas s, exec (gas + 4) pc s =
        exec gas (if !(peek20 s b).equal then no else advance) (peek20 s b))
      (add : ∀ gas s, exec (gas + 1) advance s = exec gas next (s.put .X20 (s.get .X20 + 1)))
      (more : Letters no next stop bs) : Letters no pc stop (b :: bs)

inductive Compare (pc hit miss : Int64) (name : List UInt8) : Prop where
  | mk {start first}
      (check : ∀ gas s, exec (gas + 2) pc s =
        let t := compared s .X6 (.ofNat 64 name.length)
        exec gas (if !t.equal then miss else start) t)
      (move : ∀ gas s, exec (gas + 1) start s = exec gas first (s.put .X20 (s.get .X14)))
      (letters : Letters miss first hit name)

def substituted (s : CPU.State) (b : UInt8) :=
  let p := mask (s.get .X14)
  (((s.put .X1 (CPU.widen b)).put .X27 p).write p b).put .X3 (s.get .X14 + 1)

def Substitute (pc dst : Int64) (b : UInt8) : Prop :=
  ∀ gas s, exec (gas + 5) pc s = exec gas dst (substituted s b)

inductive Checks {α : Type} (stop : Int64) (key : α → List UInt8)
    (byte : α → UInt8) (dest : α → Int64) : Int64 → List α → Prop where
  | done : Checks stop key byte dest stop []
  | cons {pc hit miss k ks}
      (test : Compare pc hit miss (key k))
      (replace : Substitute hit (dest k) (byte k))
      (more : Checks stop key byte dest miss ks) : Checks stop key byte dest pc (k :: ks)

abbrev Table := Checks pc%L.scan_after_MOD spelling keywordByte afterKeyword

end Names
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
