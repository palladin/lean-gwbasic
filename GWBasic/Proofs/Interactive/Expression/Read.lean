import GWBasic.Proofs.Interactive.Expression.Scalar
import GWBasic.Proofs.Interactive.Expression.Unary

/-! Successful primary expressions use the same readPacked routine
as LIST. A scalar read uses the normalized value stored in the slot. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Spec.Parser (operand expression primary rejectAfter)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}
variable {st : Stack} {budget : Nat} {kind : Option NumericType} {finish : Finish}

verify_pc L.variable .. L.loadNumber_16

theorem badName (h : Context s p stop st xs m) (bad : ¬Scalar.letter (head xs))
    (base : reserve p + 240 ≤ budget) (lo : budget + cost xs ≤ gas+39)
    (err : evaluate s.work.vars (splitArgs xs).1 = .error .syntaxError) :
    Step s p stop st xs budget (evaluate s.work.vars (splitArgs xs).1) (exec gas pc%L.variable m) := by
  obtain ⟨j, rfl⟩ : ∃ j, gas = j+4+1 := ⟨gas-5, by omega⟩
  have link : Frame m (m.put .X30 pc%L.variable_4) [.X30] := Frame.refl.put (by decide)
  obtain ⟨g, t, fuel, step, ft⟩ := Scalar.validate (h.cur.keep link) j
  rw [ite_eq_right bad] at step
  rw [more (step%L.variable _), step, err]
  intro finish _
  exact diagnostic .syntaxError ((h.status.keep link).keep ft) (by omega)

theorem readVariable {c : Char} (h : Context s p stop st (.char c :: xs) m)
    (name : 65 ≤ c.toNat ∧ c.toNat < 91)
    (base : reserve p + 240 ≤ budget) (lo : budget + cost (.char c :: xs) ≤ gas+39) :
    Step s p stop st (.char c :: xs) budget (evaluate s.work.vars (splitArgs (.char c :: xs)).1)
      (exec gas pc%L.variable m) := by
  have one : tokenWeight (.char c) = 1 := rfl
  rw [cost, size_cons, weight_cons, one] at lo
  obtain ⟨j, rfl⟩ : ∃ j, gas = j+6*size xs+24+1 := ⟨gas-(25+6*size xs), by omega⟩
  obtain ⟨g, a, ys, k, i, fuel, step, fr, cur, spelling, char, fmt, pos⟩ :=
    Scalar.call h.cur h.shape name pc%L.variable_4 j
  have used := spelling.used
  have ctx := h.move fr cur spelling.shape spelling.free used.suffix
  have wt := used.weight
  rw [weight_cons, one] at wt
  obtain ⟨u, rfl⟩ : ∃ u, g = u+1+57+1 := ⟨g-59, by omega⟩
  have mem := ctx.status.active.stored
  have fit : slot i k + bytes (scalar s.work i k).kind ≤ 65536 := by
    rw [mem.typed]; cases k <;> simp [slot, bytes] <;> omega
  obtain ⟨l, t, left, load, ft, _, held⟩ := Packed.readCall (u+1) pc%L.variable_8 fit
    (by rw [mem.typed]; exact fmt) pos (mem.values i k)
  obtain ⟨q, rfl⟩ := splitGas l 1
  have call : exec (u+1+57) pc%L.readPacked (a.put .X30 pc%L.variable_8) = _ := segment_exec load
  have first : exec (j+6*size xs+24) pc%L.scalar (m.put .X30 pc%L.variable_4) = _ := step
  rw [more (step%L.variable _), first, more (step%L.variable_4 _), call, more (step%L.variable_8 _)]
  have held' : Holds t (s.work.vars.read ⟨c,k⟩) := by
    rw [char, ← Conversion.storage]; exact held
  have no := Scalar.plain name
  have alpha := (upperChar (h.shape.shape.char rfl)).mpr name
  have parse : operand (splitArgs (.char c :: xs)).1 =
      .ok (.variable ⟨c,k⟩, (splitArgs ys).1) := by
    rw [split_cons _ (by simp [no.1]) (by simp [no.2.1]) (by simp [no.2.2.1])]
    simp [operand, primary, no.2.2.1, no.2.2.2.1, no.2.2.2.2.1, no.2.2.2.2.2.1,
      no.2.2.2.2.2.2, alpha, spelling.parse]
  rw [parsed _ parse, Expr.eval, Evaluation.bind]
  exact resolved (ctx.keep ft) held' used (by omega : reserve p ≤ budget) (by unfold cost; omega)


variable {cap : Nat}

/-- The packed numeric and bare-point readers are shared by expressions
and INPUT fields. Only the continuation after atomEnd differs. -/
abbrev numberRegs : List XReg := [.X15,.X1,.X4,.X27,.X30] ++ Packed.loadRegs

private theorem loadNumber (h : Cursor stop (.numeric v :: xs) m cap)
    (fmt : m.get .X15 = width v.kind) (lo : budget+67+leading (packed xs)*5 ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.loadNumber m = exec g pc%L.atomEnd t ∧
      Frame m t numberRegs ∧ Cursor stop (spaces xs) t cap ∧ Holds t v := by
  obtain ⟨j, rfl⟩ : ∃ j, gas = j+57+2 := ⟨gas-59, by omega⟩
  let a := m.put .X19 (m.get .X4+1)
  have fa : Frame m a [.X19] := Frame.refl.put (by decide)
  have pos : a.get .X19 = .ofNat 64 (address stop (.numeric v :: xs)+1) := by
    simp [a, get_put, h.ptr, BitVec.ofNat_add]
  obtain ⟨g, b, low, load, fb, ptr, held⟩ := (h.toBuffer.keep fa.mem).readCall
    ((fa.reg _ (by decide)).trans fmt) pos pc%L.loadNumber_8 j
  have call : exec (j+57) pc%L.readPacked (a.put .X30 pc%L.loadNumber_8) = _ := segment_exec load
  obtain ⟨u, rfl⟩ : ∃ u, g = u+1+5+leading (packed xs)*5+2 :=
    ⟨g-(8+leading (packed xs)*5), by omega⟩
  let c := (b.put .X4 (b.get .X19)).put .X30 pc%L.loadNumber_16
  have fc : Frame b c [.X4,.X30] := (Frame.refl.put (by decide)).put (by decide)
  have buf := h.toBuffer.tail.keep (fc.mem.trans (fb.mem.trans fa.mem))
  obtain ⟨t, read, ft, cur⟩ := skip buf (by simp [c, get_put, ptr]) (u+1)
  rw [show CPU.returnPC c .X30 = pc%L.loadNumber_16 by simp [CPU.returnPC, c, get_put]; rfl] at read
  execute_pc L.loadNumber .. L.loadNumber_4
  rw [call]
  execute_pc L.loadNumber_8 .. L.loadNumber_12
  rw [read, more (step%L.loadNumber_16 _)]
  have f : Frame b t nextRegs := (fc.weaken (by decide)).trans (ft.weaken (by decide))
  exact ⟨u,t,by omega,rfl,((fa.weaken (by decide)).trans (fb.weaken (by decide))).trans
    (f.weaken (by decide)),cur,held.frame f⟩

def numericPC : NumericType → Int64
  | .integer => pc%L.loadNumber
  | .single => pc%L.singleToken
  | .double => pc%L.doubleToken

theorem readNumber (h : Cursor stop (.numeric v :: xs) m cap) (init : Init m)
    (lo : budget+69+leading (packed xs)*5 ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas (numericPC v.kind) m = exec g pc%L.atomEnd t ∧
      Frame m t numberRegs ∧ Cursor stop (spaces xs) t cap ∧ Holds t v := by
  cases v with
  | integer z => exact loadNumber h init.kind (by omega)
  | single f =>
    obtain ⟨j, rfl⟩ := splitGas gas 2
    rw [Value.kind, numericPC]
    execute_pc L.singleToken .. L.singleToken_4
    have fr : Frame m (m.put .X15 4) [.X15] := Frame.refl.put (by decide)
    obtain ⟨g,t,left,run,ft,cur,val⟩ := loadNumber (h.keep fr) (by rw [get_put, ite_eq_left rfl]; rfl)
      (by omega : budget+67+leading (packed xs)*5 ≤ j)
    exact ⟨g,t,left,run,(fr.weaken (by decide)).trans ft,cur,val⟩
  | double f =>
    obtain ⟨j, rfl⟩ := splitGas gas 1
    rw [Value.kind, numericPC, more (step%L.doubleToken _)]
    have fr : Frame m (m.put .X15 8) [.X15] := Frame.refl.put (by decide)
    obtain ⟨g,t,left,run,ft,cur,val⟩ := loadNumber (h.keep fr) (by rw [get_put, ite_eq_left rfl]; rfl)
      (by omega : budget+67+leading (packed xs)*5 ≤ j)
    exact ⟨g,t,left,run,(fr.weaken (by decide)).trans ft,cur,val⟩

theorem readPoint (h : Cursor stop (.char '.' :: xs) m cap) (init : Init m)
    (lo : budget+9+leading (packed xs)*5 ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.barePoint m = exec g pc%L.atomEnd t ∧
      Frame m t numberRegs ∧ Cursor stop (spaces xs) t cap ∧ Holds t (.single ⟨0⟩) := by
  obtain ⟨u, rfl⟩ : ∃ u, gas = u+1+5+leading (packed xs)*5+3 :=
    ⟨gas-(9+leading (packed xs)*5), by omega⟩
  let a := m.put .X15 4
  have fr : Frame m a [.X15] := Frame.refl.put (by decide)
  have zero : Holds a (.single ⟨0⟩) := by
    refine ⟨(fr.reg _ (by decide)).trans init.sign, ?_, (fr.reg _ (by decide)).trans init.exponent, ?_⟩
    · simp [a, get_put]; rfl
    · rw [fr.reg _ (by decide), init.value]; rfl
  have ctx := h.keep fr
  obtain ⟨t, read, ft, cur⟩ := nextCall ctx.toBuffer ctx.ptr rfl pc%L.barePoint_8 (u+1)
  change exec (u+1+5+leading (packed xs)*5+1) pc%L.nextChar (a.put .X30 pc%L.barePoint_8) = _ at read
  rw [more (step%L.barePoint _), more (step%L.barePoint_4 _), read, more (step%L.barePoint_8 _)]
  exact ⟨u,t,by omega,rfl,(fr.weaken (by decide)).trans (ft.weaken (by decide)),cur,zero.frame ft⟩

theorem numeric (h : Context s p stop st (.numeric v :: xs) m) (init : Init m)
    (base : reserve p + 240 ≤ budget) (lo : budget + cost (.numeric v :: xs) ≤ gas+39) :
    Step s p stop st (.numeric v :: xs) budget (evaluate s.work.vars (splitArgs (.numeric v :: xs)).1)
      (exec gas (numericPC v.kind) m) := by
  have parse : operand (splitArgs (.numeric v :: xs)).1 =
      .ok (.literal v, (splitArgs (spaces xs)).1) := by
    rw [split_cons _ (by simp) (by simp) (by simp), split_spaces]
    dsimp only
    rw [operand] <;> first | rfl | simp
  rw [parsed _ parse, Expr.eval, Evaluation.bind]
  have ate := Consumed.one (.numeric v) xs (by simp) (by simp) (by simp)
  have diff := ate.skip h.cur.ok.tail
  obtain ⟨g,t,low,step,fr,cur,val⟩ := readNumber h.cur init
    (by omega : budget+cost (spaces xs)+308+69+leading (packed xs)*5 ≤ gas)
  rw [step]
  exact resolved (h.move fr cur (h.shape.tail rfl).spaces (spaces_twice _) ate.spaces.suffix)
    val ate.spaces (by omega : reserve p ≤ budget) low

theorem barePoint (h : Context s p stop st (.char '.' :: xs) m) (init : Init m)
    (base : reserve p + 240 ≤ budget) (lo : budget + cost (.char '.' :: xs) ≤ gas+39) :
    Step s p stop st (.char '.' :: xs) budget (evaluate s.work.vars (splitArgs (.char '.' :: xs)).1)
      (exec gas pc%L.barePoint m) := by
  have ate := Consumed.one (.char '.') xs
  have diff := ate.skip h.cur.ok.tail
  have parse : operand (splitArgs (.char '.' :: xs)).1 =
      .ok (.literal (.single ⟨0⟩), (splitArgs (spaces xs)).1) := by
    rw [split_cons _ (by decide) (by decide) (by decide), split_spaces]
    dsimp only
    rw [operand] <;> first | rfl | simp
  obtain ⟨g,t,low,step,fr,cur,val⟩ := readPoint h.cur init
    (by omega : budget+cost (spaces xs)+308+9+leading (packed xs)*5 ≤ gas)
  rw [parsed _ parse, Expr.eval, Evaluation.bind, step]
  exact resolved (h.move fr cur h.shape.tail.spaces (spaces_twice _) ate.spaces.suffix)
    val ate.spaces (by omega : reserve p ≤ budget) low

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
