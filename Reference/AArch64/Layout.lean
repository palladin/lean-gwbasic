module

public import Kraken.ToBytes

/-! A listing occupies a contiguous array of little-endian 64-bit triples.
The loader supplies the base address and record count separately. -/

@[expose] public section

namespace GWBasic.Reference.AArch64

abbrev Word := BitVec 64

structure Record where
  line : Word
  opcode : Word
  operand : Word
  deriving Repr, DecidableEq

def Record.byteSize : Nat := 24

/-- Use the same little-endian word format as Kraken's LDR semantics. -/
def Record.toBytes (r : Record) : List UInt8 :=
  r.line.toBytes 8 ++ r.opcode.toBytes 8 ++ r.operand.toBytes 8

/-- Decode the first 24 bytes, as supplied by a record-sized memory read. -/
def Record.read? (bytes : List UInt8) : Option Record :=
  if byteSize ≤ bytes.length then
    some ⟨BitVec.ofBytes 64 (bytes.take 8),
          BitVec.ofBytes 64 ((bytes.drop 8).take 8),
          BitVec.ofBytes 64 ((bytes.drop 16).take 8)⟩
  else none

theorem Record.length_toBytes (r : Record) : r.toBytes.length = byteSize := by
  simp [toBytes, BitVec.toBytes, Int.toBytes_length, byteSize]

theorem Record.read?_words {xs ys zs : List UInt8}
    (lx : xs.length = 8) (ly : ys.length = 8) (lz : zs.length = 8) :
    Record.read? (xs ++ (ys ++ zs)) =
      some ⟨BitVec.ofBytes 64 xs, BitVec.ofBytes 64 ys, BitVec.ofBytes 64 zs⟩ := by
  rw [Record.read?, ite_eq_left (by simp [lx, ly, lz, Record.byteSize]),
      List.take_left' lx, List.drop_left' lx, List.take_left' ly,
      ← List.append_assoc, List.drop_left' (by simp [lx, ly]),
      List.take_of_length_le (Nat.le_of_eq lz)]

private theorem readRecord?_toBytes (r : Record) : Record.read? r.toBytes = some r := by
  have len (w : Word) : (w.toBytes 8).length = 8 := Int.toBytes_length _ _
  have word (w : Word) : BitVec.ofBytes 64 (w.toBytes 8) = w :=
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl w
  rw [Record.toBytes, List.append_assoc, Record.read?_words (len _) (len _) (len _)]
  simp only [word]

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
  | nil => simp [Record.read?, Record.byteSize]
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

end GWBasic.Reference.AArch64
