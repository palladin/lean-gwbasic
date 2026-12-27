import GWBasic.Session.Engine.Semantics

namespace GWBasic.Session.Engine

open Kraken.AArch64 (Instr XReg)

def supported (image : Machine.Image) (i : Nat) (ins : Instr) : Bool :=
  (Machine.rule image.labels image.code.size i ins).isSome

def valid (image : Machine.Image) : Bool :=
  decide (2 ≤ image.code.size ∧ image.code.size < 65536) &&
    (List.range image.code.size).all fun i => image.code[i]?.any (supported image i)

structure Checked where
  image : Machine.Image
  valid : Engine.valid image

instance : Inhabited Checked where
  default :=
    let ret : Instr := ⟨.W64, .RET XReg.X30⟩
    ⟨⟨#[ret, ret], ⟨fun _ => none⟩, ∅⟩, by decide⟩

theorem Checked.bounds (g : Checked) : 2 ≤ g.image.code.size ∧ g.image.code.size < 65536 := by
  have ok := g.valid
  rw [Engine.valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.1

theorem Checked.fetch (g : Checked) {s : State} (h : Safe g.image.code.size s) :
    ∃ ins, g.image.code[index s.pc]? = some ins ∧ supported g.image (index s.pc) ins := by
  have pos := h.pc
  simp only [addressOK, decide_eq_true_eq] at pos
  have ok := g.valid
  rw [Engine.valid, Bool.and_eq_true, List.all_eq_true] at ok
  have v := ok.2 (index s.pc) (by rw [List.mem_range, index]; omega)
  cases eq : g.image.code[index s.pc]? with
  | none => rw [eq] at v; contradiction
  | some ins => rw [eq] at v; exact ⟨ins, rfl, v⟩

theorem Checked.start (g : Checked) : addressOK g.image.code.size 0 := by
  have := g.bounds
  simp [addressOK]; omega

theorem Checked.interrupt (g : Checked) : addressOK g.image.code.size (offset 1) := by
  have := g.bounds
  rw [addressOK, decide_eq_true_eq]
  change 0 ≤ (4 : Int) ∧ 4 < 4 * (g.image.code.size : Int) ∧ 4 % 4 = 0
  omega

theorem Checked.initial (g : Checked) : Safe g.image.code.size {} := by
  refine ⟨g.start, ?_, ?_, by simp [State.get], by simp [State.get, mask]⟩ <;>
    simpa [returnPC, State.get] using! g.start

theorem Safe.submit (g : Checked) {s : State} (h : Safe g.image.code.size s) (line : List UInt8) :
    Safe g.image.code.size (Engine.submit s line) := by
  have go (xs : List (UInt8 × Nat)) (w : State) (hw : Safe g.image.code.size w) :
      Safe g.image.code.size (xs.foldl (fun w (b, i) => w.write (.ofNat 64 i) b) w) := by
    induction xs generalizing w with
    | nil => exact hw
    | cons p ps ih => exact ih _ ⟨hw.pc, hw.lr, hw.link, hw.base, hw.scratch⟩
  exact go _ _ (h.atPC g.start)

def checkedProgram : Except String Checked := do
  let image ← Machine.indexCode AArch64.Command.code
  if h : valid image then return ⟨image, h⟩
  for i in [:image.code.size] do
    let some ins := image.code[i]? | throw "Invalid interpreter PC"
    unless supported image i ins do
      throw s!"Unsupported instruction at {offset i}: {Kraken.AArch64.print [.instr ins]}"
  throw "Invalid interpreter size"

#guard checkedProgram.isOk

def interpreter : Checked :=
  match checkedProgram with
  | .ok g => g
  | .error msg => panic! msg

def program := interpreter.image

end GWBasic.Session.Engine
