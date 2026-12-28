import Reference.AArch64.Opcode

namespace GWBasic.Reference.AArch64

inductive EncodingError where
  | lineOutOfRange (line : LineNumber)
  | targetOutOfRange (line target : LineNumber)
  | valueOutOfRange (line : LineNumber) (value : Int)
  deriving Repr, DecidableEq

abbrev Line := LineNumber × Statement

namespace Record

def printCode := Opcode.print.word
def gotoCode := Opcode.goto.word
def endCode := Opcode.endProgram.word

private def literal (pc : LineNumber) (line : Word) (op : Opcode) (value : Int) :
    Except EncodingError Record :=
  if -2^63 ≤ value ∧ value < 2^63 then
    .ok ⟨line, op.word, BitVec.ofInt 64 value⟩
  else .error (.valueOutOfRange pc value)

/-- Only the width of a GOTO target is checked. Its existence matters at execution time. -/
def ofLine (entry : Line) : Except EncodingError Record :=
  if h : entry.1 < 2^64 then
    let line : Word := BitVec.ofNatLT _ h
    match entry.2 with
    | .print (.literal value) => literal entry.1 line .print value
    | .print (.variable v) => .ok ⟨line, Opcode.printVar.word, slot v⟩
    | .assign dest (.literal value) => literal entry.1 line (.assign dest) value
    | .assign dest (.variable v) => .ok ⟨line, (Opcode.copy dest).word, slot v⟩
    | .goto target =>
      if ht : target < 2^64 then
        .ok ⟨line, gotoCode, BitVec.ofNatLT _ ht⟩
      else .error (.targetOutOfRange entry.1 target)
    | .endProgram => .ok ⟨line, endCode, 0⟩
    | .skip => .ok ⟨line, Opcode.skip.word, 0⟩
    | .invalid err => .ok ⟨line, Opcode.invalid.word, BitVec.ofNat 64 err.code⟩
  else .error (.lineOutOfRange entry.1)

def toLine? (r : Record) : Option Line := do
  match ← Opcode.decode? r.opcode with
  | .print => return (r.line.toNat, .print (.literal r.operand.toInt))
  | .printVar => return (r.line.toNat, .print (.variable (← variableAt? r.operand)))
  | .assign dest => return (r.line.toNat, .assign dest (.literal r.operand.toInt))
  | .copy dest => return (r.line.toNat, .assign dest (.variable (← variableAt? r.operand)))
  | .goto => return (r.line.toNat, .goto r.operand.toNat)
  | .endProgram =>
    if r.operand = 0 then return (r.line.toNat, .endProgram)
    else none
  | .skip =>
    if r.operand = 0 then return (r.line.toNat, .skip)
    else none
  | .invalid => return (r.line.toNat, .invalid (← StatementError.ofCode? r.operand.toNat))

/-- How a statement is represented in the two words fetched at dispatch. -/
def Fields (op arg : Word) (stmt : Statement) : Prop :=
  match stmt with
  | .print (.literal value) => op = printCode ∧ arg.toInt = value
  | .print (.variable v) => op = Opcode.printVar.word ∧ arg = slot v
  | .assign dest (.literal value) => op = (Opcode.assign dest).word ∧ arg.toInt = value
  | .assign dest (.variable v) => op = (Opcode.copy dest).word ∧ arg = slot v
  | .goto target => op = gotoCode ∧ arg.toNat = target
  | .endProgram => op = endCode ∧ arg = 0
  | .skip => op = Opcode.skip.word ∧ arg = 0
  | .invalid err => op = Opcode.invalid.word ∧ StatementError.ofCode? arg.toNat = some err

/-- Recover the tag and operand facts used by the dispatch proof. -/
theorem toLine?_spec {r : Record} {pc : LineNumber} {stmt : Statement}
    (h : r.toLine? = some (pc, stmt)) :
    r.line.toNat = pc ∧
    Fields r.opcode r.operand stmt := by
  unfold Fields
  cases tag : Opcode.decode? r.opcode with
  | none => simp [toLine?, tag] at h
  | some op =>
    have word := Opcode.decode?_eq_some_iff.mp tag
    cases op <;> simp only [toLine?, tag, pure] at h
    case endProgram | skip =>
      split at h
      · rename_i zero
        cases h
        exact ⟨rfl, word, zero⟩
      · contradiction
    case printVar | copy =>
      cases src : variableAt? r.operand with
      | none => simp [src] at h
      | some v =>
        rw [src] at h
        cases h
        exact ⟨rfl, word, variableAt?_eq_some src⟩
    case invalid =>
      cases error : StatementError.ofCode? r.operand.toNat <;> rw [error] at h
      · contradiction
      · cases h; exact ⟨rfl, word, rfl⟩
    all_goals cases h; exact ⟨rfl, word, rfl⟩

theorem toLine?_ofLine {entry : Line} {r : Record} (h : ofLine entry = .ok r) :
    r.toLine? = some entry := by
  rcases entry with ⟨n, stmt⟩
  unfold ofLine at h
  split at h
  · cases stmt with
    | print expr | assign _ expr =>
      cases expr with
      | literal value =>
        simp only [literal] at h
        split at h
        · rename_i fits
          cases h
          simp [toLine?, BitVec.toInt_ofInt_eq_self (by decide : 0 < 64) fits.1 fits.2]
        · contradiction
      | «variable» v =>
        cases h
        simp [toLine?]
    | goto target =>
      dsimp only at h
      split at h
      · cases h; simp [toLine?, gotoCode]
      · contradiction
    | endProgram => cases h; simp [toLine?, endCode]
    | skip => cases h; simp [toLine?]
    | invalid err =>
      cases h
      cases err <;> simp [toLine?, StatementError.code, StatementError.ofCode?]
  · contradiction

end Record

def encode (program : Listing) : Except EncodingError ByteArray := do
  let records ← program.statements.mapM Record.ofLine
  return pack records

/-- Repeated line numbers denote consecutive statements. Reject descending keys. -/
def decode? (image : ByteArray) : Option Listing := do
  let records ← unpack? image
  let lines ← records.mapM Record.toLine?
  if ordered : lines.Pairwise (fun a b => a.1 ≤ b.1) then
    return ⟨lines, ordered⟩
  else none

/-- These bounds constrain the machine image only. -/
def Fits (entry : Line) : Prop :=
  entry.1 < 2^64 ∧
  match entry.2 with
  | .print (.literal value) | .assign _ (.literal value) => -2^63 ≤ value ∧ value < 2^63
  | .print (.variable _) | .assign _ (.variable _) => True
  | .goto target => target < 2^64
  | .endProgram | .skip | .invalid _ => True

private theorem ofLine_ok_iff (entry : Line) : (∃ r, Record.ofLine entry = .ok r) ↔ Fits entry := by
  rcases entry with ⟨n, stmt⟩
  by_cases hn : n < 2^64
  · cases stmt
    case' print e | assign _ e => cases e
    all_goals simp only [Record.ofLine, Record.literal, Fits, hn, true_and, dite_true]
    all_goals first | split <;> simp_all | simp
  · simp [Record.ofLine, Fits, hn]

private theorem lines_ok_iff (lines : List Line) :
    (∃ rs, lines.mapM Record.ofLine = .ok rs) ↔ ∀ line ∈ lines, Fits line := by
  induction lines with
  | nil => simp [Pure.pure, Except.pure]
  | cons line lines ih =>
    rw [List.mapM_cons, List.forall_mem_cons, ← ih, ← ofLine_ok_iff]
    cases Record.ofLine line <;> cases lines.mapM Record.ofLine <;>
      simp [Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem encode_ok_iff (program : Listing) :
    (∃ image, encode program = .ok image) ↔ ∀ line ∈ program.statements, Fits line := by
  rw [← lines_ok_iff, encode]
  cases program.statements.mapM Record.ofLine <;> simp [Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem encoded_lines {lines : List Line} {rs : List Record}
    (h : lines.mapM Record.ofLine = .ok rs) :
    rs.length = lines.length ∧ rs.mapM Record.toLine? = some lines ∧
    ∀ i : Nat, rs[i]?.bind Record.toLine? = lines[i]? := by
  induction lines generalizing rs with
  | nil =>
    rw [List.mapM_nil] at h
    cases h
    exact ⟨rfl, rfl, fun _ => rfl⟩
  | cons line lines ih =>
    rw [List.mapM_cons] at h
    cases he : Record.ofLine line with
    | error err => rw [he] at h; contradiction
    | ok r =>
      rw [he] at h
      cases ht : lines.mapM Record.ofLine with
      | error err => rw [ht] at h; contradiction
      | ok tail =>
        rw [ht] at h
        cases h
        obtain ⟨len, decoded, fetch⟩ := ih ht
        refine ⟨congrArg Nat.succ len, ?_, ?_⟩
        · simp [List.mapM_cons, Record.toLine?_ofLine he, decoded]
        · intro i
          cases i with
          | zero => exact Record.toLine?_ofLine he
          | succ i => exact fetch i

/-- The properties of a listing image needed to relate a machine fetch to BASIC. -/
structure IsEncoding (program : Listing) (image : ByteArray) : Prop where
  size : image.size = program.statements.length * Record.byteSize
  decode : decode? image = some program
  fetch (i : Nat) : (readAt? image (i * Record.byteSize)).bind Record.toLine? = program.statements[i]?

theorem encode_spec {program : Listing} {image : ByteArray} (h : encode program = .ok image) :
    IsEncoding program image := by
  unfold encode at h
  cases hr : program.statements.mapM Record.ofLine with
  | error err => rw [hr] at h; contradiction
  | ok rs =>
    rw [hr] at h
    cases h
    obtain ⟨len, decoded, fetch⟩ := encoded_lines hr
    constructor
    · rw [pack_size, len]
    · simp [decode?, unpack?_pack, decoded, program.ordered]
    · intro i
      rw [readAt?_pack]
      exact fetch i

end GWBasic.Reference.AArch64
