import GWBasic.Proofs.Text.Expression.Builtin.Integer
import GWBasic.Proofs.Text.Expression.Calls.Delimiter
import GWBasic.Proofs.Text.Expression.Steps
import GWBasic.Proofs.Interactive.Decimal.Val

/-! The expression cursor and line number are on the stack. VAL can change its input page and the decimal staging region. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Val

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas compared get_compared compared_eq compared_ge get_write)
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At)
open Spec (Value)
open Interactive.Entry.Reader (chars char_code digit)
open Spec.Expression (valBlank)

variable {s t r : CPU.State} {pc dst : Int64} {gas cost need n j k p : Nat}
  {m u : MachineState} {rs : List XReg} {d e : MachineData} {i : Word}
  {v : Value} {x : String} {bs out tail : List UInt8} {b : UInt8} {neg : Bool}


open Entry.Scan.Extended.Decimal.Val (saved)

structure Protected (s t : CPU.State) : Prop where
  low : ∀ {i bs}, bytesAt s i bs → 256 ≤ i → i + bs.length ≤ 63600 → bytesAt t i bs
  high : ∀ {i bs}, bytesAt s i bs → 64000 ≤ i → i + bs.length ≤ 65536 → bytesAt t i bs
  reg : ∀ r ∈ saved, t.get r = s.get r

theorem Protected.frame (fr : Frame s t rs) (fixed : ∀ r ∈ saved, r ∉ rs := by decide) : Protected s t :=
  ⟨fun buf _ _ => buf.same fr.mem,fun buf _ _ => buf.same fr.mem,
    fun r hr => fr.reg r (fixed _ hr)⟩

theorem Protected.trans (h : Protected s t) (next : Protected t r) : Protected s r :=
  ⟨fun buf lo hi => next.low (h.low buf lo hi) lo hi,
    fun buf lo hi => next.high (h.high buf lo hi) lo hi,
    fun a ha => (next.reg a ha).trans (h.reg a ha)⟩

/-- The nondecimal paths can branch directly to the BASIC error handler.
They must leave X12 pointing at the source line throughout. -/
structure Memory (s t : CPU.State) : Prop extends Protected s t where
  line : t.get .X12 = s.get .X12

theorem Memory.frame (fr : Frame s t rs) (fixed : ∀ r ∈ XReg.X12::saved, r ∉ rs := by decide) :
    Memory s t :=
  ⟨.frame fr (fun r hr => fixed r (List.mem_cons_of_mem _ hr)),
    fr.reg _ (fixed _ (List.mem_cons_self ..))⟩

theorem Memory.trans (h : Memory s t) (next : Memory t r) : Memory s r :=
  ⟨h.toProtected.trans next.toProtected,next.line.trans h.line⟩

theorem Memory.byte (s : CPU.State) (idx : j < 256) (b : UInt8) :
    Memory s (s.write (.ofNat 64 j) b) :=
  ⟨⟨fun buf lo hi => buf.write (by omega) (by omega) (.inl (by omega)),
    fun buf lo hi => buf.write hi (by omega) (.inl (by omega)),fun _ _ => rfl⟩,rfl⟩

theorem Protected.decimal (h : Entry.Scan.Extended.Decimal.Val.Kept s t) : Protected s t :=
  ⟨fun buf _ hi => h.low buf hi,h.high,h.reg⟩

def takeByte (b : UInt8) := !valBlank (Char.ofNat b.toNat)

theorem filtered (h : StringAt d i x) :
    chars ((Variables.chars x).filter takeByte) = x.toList.filter (fun c => !valBlank c) := by
  have eq : chars (Variables.chars x) = x.toList := by
    unfold chars Variables.chars
    rw [List.map_map]
    refine List.map_congr_left (g:=id) ?_ |>.trans (List.map_id _)
    intro c mem
    have le := h.bytes c mem
    change Char.ofNat c.toNat.toUInt8.toNat = c
    rw [show c.toNat.toUInt8.toNat = c.toNat from Nat.mod_eq_of_lt (by omega),Char.ofNat_toNat]
  conv => rhs;rw [←eq]
  rw [chars,chars,List.filter_map];rfl

theorem takeByte_iff (b : UInt8) :
    takeByte b = true ↔ b ≠ 32 ∧ b ≠ 9 ∧ b ≠ 10 := by
  revert b;decide +kernel

structure Span (s : CPU.State) (d : MachineData) (i : Word) (x : String)
    (j : Nat) (out : List UInt8) : Prop where
  slot : StringAt d i x
  pos : j ≤ x.length
  size : out.length ≤ j
  src : s.get .X17 = address i
  len : s.get .X8 = .ofNat 64 x.length
  idx : s.get .X3 = .ofNat 64 j
  dest : s.get .X2 = .ofNat 64 out.length
  bytes : bytesAt s 0 out

end GWBasic.Proofs.Text.Expression.Builtin.Val
