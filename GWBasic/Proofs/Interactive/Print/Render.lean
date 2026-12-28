import GWBasic.Proofs.Interactive.Expression.Single

namespace GWBasic.Proofs.Interactive.Entry.Flow.Printing

open GWBasic.Core GWBasic.AArch64
open Spec (Code spaces)
open Expression (reserve reserve_le)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop col : Nat} {xs : Code}

def finish (s : Spec.State) (p : Spec.Cursor) (tail : Code) (column : Nat) :
    Option Spec.Diagnostic → Spec.Response
  | none => Spec.advance .terminal {s with column} {p with body := tail}
  | some d => Spec.report .terminal {s with column} p.line d

def items (s : Spec.State) (p : Spec.Cursor) (tail : Code) :=
  Spec.printItems.render .terminal s.work.vars (finish s p tail)

def render (s : Spec.State) (p : Spec.Cursor) (xs : Code) (n : Nat) (suppress : Bool) :=
  items s p (splitArgs xs).2 s.column suppress (Spec.Parser.printItems.loop n (splitArgs xs).1)

/-- The expression evaluator and the decimal formatter share this
budget. The weight decreases even when two numbers are adjacent. -/
def budget (p : Spec.Cursor) (xs : Code) := reserve p + 2000 + 5880*weight xs + 6*size xs

def entry (suppress : Bool) : Int64 := if suppress then pc%L.nextItem else pc%L.printFirst

def Loop (n : Nat) : Prop :=
  ∀ {s p stop xs m gas} (suppress : Bool), Status s p stop m → Cursor stop xs m → Reach xs →
    spaces xs = xs → (splitArgs xs).1.length ≤ n → budget p xs ≤ gas →
    Sim (render s p xs n suppress) (exec gas (entry suppress) m)

verify_pc L.printEol .. L.endPrint_4

private theorem crlf : Message pc%L.printEol_8 pc%L.printEol_24 [13,10] := by emit_bytes

private theorem newline (m : CPU.State) (gas : Nat) :
    ∃ t, exec (gas+11) pc%L.endPrint m = output [13,10] (exec gas pc%L.afterStatement t) ∧
      Frame m t Display.newlineRegs ∧ t.get .X13 = 0 := by
  let a := m.put .X30 pc%L.endPrint_4
  have fa : Frame m a Display.newlineRegs := Frame.refl.put (by decide)
  obtain ⟨t,run,ft,last⟩ := Display.newline a (gas+1)
  have link : CPU.returnPC a .X30 = pc%L.endPrint_4 := by simp [a, CPU.returnPC, get_put]; rfl
  rw [link, more (step%L.endPrint_4 _)] at run
  rw [more (step%L.endPrint _)]
  exact ⟨t,run,fa.trans ft,last⟩

private theorem endLine (ok : col ≤ 80) (column : m.get .X13 = .ofNat 64 col) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+20) pc%L.printEol m =
      output (encoded (if col == 80 then "\r\n\r\n" else "\r\n")) (exec g pc%L.afterStatement t) ∧
      Frame m t Display.newlineRegs ∧ t.get .X13 = 0 := by
  let a := compared m .X13 80
  have fa : Frame m a Display.newlineRegs := Frame.refl.cmp
  have test : (!a.equal) = true ↔ col ≠ 80 := by
    rw [compared_eq, Bool.not_eq_true', beq_eq_false_iff_ne, column]
    exact not_congr (Store.ofNat_eq (by omega) (by decide : 80 < 2^64))
  execute_pc L.printEol .. L.printEol_4
  by_cases full : col = 80
  · rw [ite_eq_right (mt test.mp (fun ne => ne full)), ite_eq_left (beq_iff_eq.mpr full)]
    obtain ⟨b,fb,out⟩ := crlf.frame a (gas+12)
    change exec (gas+18) pc%L.printEol_8 a = _ at out
    obtain ⟨t,run,ft,last⟩ := newline (b.put .X13 0) gas
    rw [out, more (step%L.printEol_24 _), run]
    exact ⟨gas,t,Nat.le_refl _,rfl,((fa.trans (fb.weaken (by decide))).put (by decide)).trans ft,last⟩
  rw [ite_eq_left (test.mpr full), ite_eq_right (mt beq_iff_eq.mp full)]
  obtain ⟨t,run,ft,last⟩ := newline a (gas+7)
  exact ⟨gas+7,t,by omega,run,fa.trans ft,last⟩

theorem done (n : Nat) (suppress : Bool) (h : Status s p stop m) (cur : Cursor stop xs m)
    (shape : Reach xs) (empty : (splitArgs xs).1 = []) (lo : reserve p + 20 ≤ gas) :
    Sim (render s p xs n suppress) (exec gas (if suppress then pc%L.afterStatement else pc%L.printEol) m) := by
  have edge := split_boundary_part empty
  have reach := Expression.reachAfter shape edge
  have := reserve_le p
  rw [render, empty, Spec.Parser.printItems.loop, items, Spec.printItems.render]
  cases suppress with
  | true => exact afterStatement h.active h.place reach cur edge (by omega)
  | false =>
    obtain ⟨k, rfl⟩ := splitGas gas 20
    obtain ⟨g,t,fuel,run,fr,last⟩ := endLine h.active.width h.active.column k
    simp only [Bool.false_eq_true, ite_false, run]
    have st := h.col fr (by decide : 0 ≤ 80) last
    exact Match.output _ (afterStatement st.active st.place reach (cur.keep fr) edge (by omega))

end GWBasic.Proofs.Interactive.Entry.Flow.Printing
