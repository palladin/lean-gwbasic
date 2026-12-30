import GWBasic.Proofs.Text.Expression.Builtin.Mid.Guard

/-! One checked indexed load, two cursor increments and one indexed store. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Builtin
open Screen (mark)
open Statement (spelling)
open Interactive.Entry.Flow (head_cons)
variable {next : Int64} {rs : List XReg} {zs tail : Code}

variable {f : Fn}

open Calls (Link Space Slot SavedSlots)
open Temps (skipCost)
open Control.Path (nextRegs)
variable {c : Context st dst f} {target : Int64}
variable {done : Action.Done Datum} {x : String} {i : Word}


namespace Mid

open Temps (ptr position plus)
open High (HasByte writeByte)
open Literal (Copied)
variable {j count first : Nat} {e : MachineData} {c : Context st dst .mid}

verify_text L.substringByte_20 .. L.substringByte_24
verify_text L.substringByte_32 .. L.substringByte_32

abbrev regs : List XReg := [.X0,.X20,.X3]

theorem put (h : At (n+1) textpc%L.substringByte_28 t u) (span : Span n i x first count j s m.data)
    (lt : j < (chars x first count).length) (fr : Frame s t regs) (k : CPU.PreservesUpper m.data u.data)
    (byte : CPU.byte (t.get .X0) = (chars x first count)[j].toNat.toUInt8)
    (pos : t.get .X20 = .ofNat 64 (first+(j+1))) (inc : t.get .X3 = .ofNat 64 (j+1))
    (gas : Nat) :
    ∃ b, At (n+1) textpc%L.substringByte_32 t b ∧ Span n i x first count (j+1) t b.data ∧
      Kept n u.data b.data ∧
      Console.cycle .terminal (gas+1) (.running none u) = Console.cycle .terminal gas (.running none b) := by
  let addr := ptr n + BitVec.ofNat 64 (j+1)
  have := span.small
  have := span.amount
  have size := lt
  rw [length] at size
  have p : addr.toNat = Temps.start n + (j+1) := plus span.small (by omega)
  have hi : addr.toNat < 139264 := by rw [p,Temps.start];omega
  have mapped := h.area.mapped addr (by rw [p,Temps.start];omega) hi
  have loc : t.get .X16 + t.get .X3 = addr := by rw [(span.slot.keep fr).base,inc]
  have act := Temps.storeIndexed (pc := textpc%L.substringByte_28) (h.rep.state.data.pc t.pc)
    .X0 .X16 .X3 loc byte mapped
  obtain ⟨after,kept,eq⟩ := h.save (by omega : Temps.start n ≤ addr.toNat) hi act gas
  refine ⟨_,after,⟨span.older,kept.string span.older (span.src.keep k),span.small,span.slot.keep fr,
    span.pos,span.bound,span.amount,lt,?_,(fr.reg _ (by decide)).trans span.pointer,pos,
    (fr.reg _ (by decide)).trans span.requested,(fr.reg _ (by decide)).trans span.len,inc⟩,kept,eq⟩
  rw [List.take_succ_eq_append_getElem lt]
  have len : ((chars x first count).take j).length = j := by rw [List.length_take,Nat.min_eq_left (by omega)]
  have push := (span.copied.keep span.small (by omega) k).push span.small (by omega) (chars x first count)[j]
  rw [len] at push
  exact push

theorem copy (h : At (n+1) textpc%L.substringByte_16 s m)
    (span : Span n i x first count j s m.data) (lt : j < (chars x first count).length) (gas : Nat) :
    ∃ t u, Frame s t regs ∧ At (n+1) textpc%L.substringByte t u ∧
      Span n i x first count (j+1) t u.data ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have loc : s.get .X19 + s.get .X20 = address i + .ofNat 64 (first+j) := by rw [span.pointer,span.cursor]
  have act := Temps.loadIndexed (pc := textpc%L.substringByte_16) (h.rep.state.data.pc s.pc)
    .X0 .X19 .X20 loc (span.read lt)
  obtain ⟨a,ha,ka,xa⟩ := h.assign act (gas+4)
  let q := s.put .X0 (CPU.widen (chars x first count)[j].toNat.toUInt8)
  let w := q.put .X20 (q.get .X20 + 1)
  let t := w.put .X3 (w.get .X3 + 1)
  have fr : Frame s t regs := ((Frame.refl.put (by decide)).put (by decide)).put (by decide)
  have pos : t.get .X20 = .ofNat 64 (first+(j+1)) := by
    simp [q,w,t,get_put,span.cursor,←Nat.add_assoc]
    simp only [BitVec.ofNat_add]
  have inc : t.get .X3 = .ofNat 64 (j+1) := by
    simp [q,w,t,get_put,span.index]
    simp only [BitVec.ofNat_add]
  have byte : CPU.byte (t.get .X0) = (chars x first count)[j].toNat.toUInt8 := by
    simp [q,w,t,get_put]
    exact (by decide +kernel : ∀ b : UInt8, CPU.byte (CPU.widen b) = b) _
  obtain ⟨b,hb,kb,xb⟩ := ha.step (textstep%L.substringByte_20 q) (gas+3)
  obtain ⟨d,hd,kd,xd⟩ := hb.step (textstep%L.substringByte_24 w) (gas+2)
  have high := (ka.trans kb).trans kd
  obtain ⟨e,he,updated,ke,xe⟩ := put hd span lt fr high byte pos inc (gas+1)
  obtain ⟨u,last',ku,eq⟩ := he.step (textstep%L.substringByte_32 t) gas
  exact ⟨t,u,fr,last',updated.keep Frame.refl ku,((Kept.upper high).trans ke).trans (.upper ku),
    xa.trans (xb.trans (xd.trans (xe.trans eq)))⟩

end Mid

end Builtin

end GWBasic.Proofs.Text.Expression
