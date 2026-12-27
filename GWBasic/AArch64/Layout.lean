import Std.Tactic.BVDecide

/-! A listing occupies a contiguous array of little-endian 64-bit triples.
The loader supplies the base address and record count separately. -/

namespace GWBasic.AArch64

abbrev Word := BitVec 64

structure Record where
  line : Word
  opcode : Word
  operand : Word
  deriving Repr, DecidableEq

def Record.byteSize : Nat := 24

private def bytesLE (w : Word) : List UInt8 :=
  let byte := fun i => UInt8.ofBitVec (w.extractLsb' i 8)
  [byte 0, byte 8, byte 16, byte 24, byte 32, byte 40, byte 48, byte 56]

private def readLE? : List UInt8 → Option (Word × List UInt8)
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    some (h.toBitVec ++ g.toBitVec ++ f.toBitVec ++ e.toBitVec ++
          d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec, rest)
  | _ => none

private theorem readLE?_bytesLE (w : Word) (rest : List UInt8) :
    readLE? (bytesLE w ++ rest) = some (w, rest) := by
  simp [bytesLE, readLE?]
  bv_decide

def Record.toBytes (r : Record) : List UInt8 :=
  bytesLE r.line ++ bytesLE r.opcode ++ bytesLE r.operand

/-- Decode the first 24 bytes, as supplied by a record-sized memory read. -/
def Record.read? (bytes : List UInt8) : Option Record := do
  let (line, rest) ← readLE? bytes
  let (opcode, rest) ← readLE? rest
  let (operand, _) ← readLE? rest
  return ⟨line, opcode, operand⟩

theorem Record.length_toBytes (r : Record) : r.toBytes.length = byteSize := rfl

private theorem readRecord?_toBytes (r : Record) : Record.read? r.toBytes = some r := by
  have last := readLE?_bytesLE r.operand []
  rw [List.append_nil] at last
  simp [Record.read?, Record.toBytes, List.append_assoc, readLE?_bytesLE, last]

def pack (records : List Record) : ByteArray :=
  (records.flatMap Record.toBytes).toByteArray

theorem pack_size (records : List Record) :
    (pack records).size = records.length * Record.byteSize := by
  simp [pack, List.length_flatMap, Record.length_toBytes, List.map_const', List.sum_replicate_nat]

/-- Read a record at a byte offset relative to the start of the listing. -/
def readAt? (image : ByteArray) (offset : Nat) : Option Record :=
  Record.read? (image.extract offset (offset + Record.byteSize)).data.toList

theorem readAt?_pack (records : List Record) (i : Nat) :
    readAt? (pack records) (i * Record.byteSize) = records[i]? := by
  simp only [readAt?, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left, pack, List.toList_data_toByteArray]
  induction records generalizing i with
  | nil => simp [Record.read?, readLE?]
  | cons r rs ih =>
    cases i with
    | zero =>
      rw [Nat.zero_mul, List.drop_zero, List.flatMap_cons, ← r.length_toBytes, List.take_left,
          readRecord?_toBytes, List.getElem?_cons_zero]
    | succ i =>
      rw [List.getElem?_cons_succ, Nat.succ_mul, Nat.add_comm, ← List.drop_drop,
          List.flatMap_cons, ← r.length_toBytes, List.drop_left]
      exact ih i

/-- Reject any trailing partial record. -/
def unpack? (image : ByteArray) : Option (List Record) :=
  if image.size % Record.byteSize = 0 then
    (List.range (image.size / Record.byteSize)).mapM fun i => readAt? image (i * Record.byteSize)
  else none

theorem unpack?_pack (records : List Record) : unpack? (pack records) = some records := by
  simp only [unpack?, pack_size, Nat.mul_mod_left, ite_true,
    Nat.mul_div_cancel _ (by decide : 0 < Record.byteSize), readAt?_pack]
  induction records with
  | nil => rfl
  | cons r rs ih =>
    simp [List.range_succ_eq_map, List.mapM_cons, List.mapM_map, Function.comp_def, ih]

end GWBasic.AArch64
