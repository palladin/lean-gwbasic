import GWBasic.Proofs.Text.Numbered
import GWBasic.Proofs.Text.RecordSize
import GWBasic.Proofs.Interactive.Store.Valid

/-! Synchronize corresponding records without assuming equal token
lists. The same source gives rise to a high-level line and a packed
line. A successful edit keeps that correspondence and strict ordering. -/

namespace GWBasic.Proofs.Text

open Core Interactive
open Interactive.Entry.Store.Extended (Valid)
open Spec (Line Workspace Diagnostic)
open Interactive.Entry.Reader (chars)

structure Row where
  number : Nat
  text : List UInt8
  legal : LineOK text

namespace Row

def source (l : Row) : Line :=
  ⟨l.number, (Spec.Tokenizer.scanLine.loop Spec.textKeywords l.text.length false (chars l.text)).1,
    some (Spec.expand (Spec.Tokenizer.listingCode Spec.textKeywords l.text.length false (chars l.text)))⟩

def encoded (l : Row) : Line :=
  ⟨l.number, Record.pack l.text.length false (chars l.text),none⟩

theorem size (l : Row) :
    Spec.textSize l.source.body = (l.encoded.body.map Spec.Token.size).sum := by
  have eq : (l.encoded.body.flatMap tokenBytes).length = (l.encoded.body.map Spec.Token.size).sum := by
    simp [List.length_flatMap, token_size]
  rw [← eq, encoded, Record.pack_bytes]
  exact (Measure.loop _ _ _).size

theorem used (ls : List Row) :
    Spec.textUsed (ls.map source) = Spec.used (ls.map encoded) := by
  simp only [Spec.textUsed, Spec.used, List.foldl_map, size]

def update (ls : List Row) (l : Row) : Except Diagnostic (List Row) :=
  let before := ls.takeWhile (·.number < l.number)
  let after := ls.drop before.length
  let replace := after.head?.any (·.number == l.number)
  let remove := (Spec.spaces l.source.body).isEmpty
  if remove && !replace then .error .undefinedLine
  else
    let rest := if replace then after.tail else after
    let lines := before ++ if remove then rest else l :: rest
    if Spec.textUsed (lines.map source) > programCapacity.toNat then .error .memory
    else .ok lines

def result (f : Row → Line) (n : Nat) :
    Except Diagnostic (List Row) → Except Diagnostic Workspace
  | .error d => .error d
  | .ok ls => .ok {lines := ls.map f, current := n}

theorem edit {w : Workspace} (ls : List Row) (l : Row) (f : Row → Line)
    (size : List Line → Nat) (stored : w.lines = ls.map f)
    (num : ∀ r, (f r).number = r.number)
    (blank : (Spec.spaces (f l).body).isEmpty = (Spec.spaces l.source.body).isEmpty)
    (capacity : ∀ rows : List Row, size (rows.map f) = Spec.textUsed (rows.map source)) :
    w.editWith size (f l) = result f l.number (update ls l) := by
  simp only [Workspace.editWith, stored, List.takeWhile_map, num, Function.comp_def,
    List.length_map, ← List.map_drop, List.head?_map, Option.any_map, blank, update]
  split
  · rfl
  · split <;> split <;> simp only [← List.map_tail, ← List.map_cons, ← List.map_append, capacity]
    all_goals split <;> rfl

end Row

structure Table (w packed : Workspace) : Prop where
  valid : Valid packed
  current : w.current = packed.current
  rows : ∃ ls : List Row, w.lines = ls.map Row.source ∧ packed.lines = ls.map Row.encoded

theorem Table.empty : Table {} {} := ⟨.initial, rfl, ⟨[], rfl, rfl⟩⟩

theorem Table.used {w packed} (h : Table w packed) :
    Spec.textUsed w.lines = Spec.used packed.lines := by
  obtain ⟨ls, a, b⟩ := h.rows
  rw [a,b,Row.used]

inductive Edits : Except Diagnostic Workspace → Except Diagnostic Workspace → Prop where
  | ok {w packed} (table : Table w packed) (vars : w.vars = []) (cells : packed.vars = []) :
      Edits (.ok w) (.ok packed)
  | error (d : Diagnostic) : Edits (.error d) (.error d)

theorem Table.edit {w packed s m line n} (h : Table w packed) (c : AtCommand packed s m line)
    (number : c.scanner.number = some n) :
    Edits (w.editWith Spec.textUsed (submittedLine c.scanner n)) (packed.edit ⟨n,Record.body c,none⟩) := by
  let r : Row := ⟨n,c.source.text,c.source.tape.legal⟩
  obtain ⟨ls, src, enc⟩ := h.rows
  have source := Row.edit ls r Row.source Spec.textUsed src (fun _ => rfl) rfl (fun _ => rfl)
  have shadow := Row.edit ls r Row.encoded Spec.used enc (fun _ => rfl)
    (Record.pack_empty ..) (fun rows => (Row.used rows).symm)
  rw [submittedLine,token_source c.source,listing_source c.source]
  change Edits (w.editWith Spec.textUsed r.source) (packed.edit r.encoded)
  have eq : packed.edit r.encoded = Row.result Row.encoded n (Row.update ls r) := shadow
  rw [source, eq]
  generalize res : Row.update ls r = outcome at eq ⊢
  cases outcome with
  | error => exact .error _
  | ok rows =>
    have len : (Interactive.Entry.Store.Extended.body r.encoded).length ≤ 2295 := by
      change ((Record.body c).flatMap tokenBytes).length ≤ 2295
      rw [Record.encoded]
      exact Nat.le_trans (bytes_fit c.source) (by decide)
    have valid := h.valid.edit (l := r.encoded) (c.scanner.bound _ number) (Record.body_ok c) len eq rfl
    exact .ok ⟨valid.1,rfl,⟨rows,rfl,rfl⟩⟩ rfl rfl

end GWBasic.Proofs.Text
