import GWBasic.Proofs.Text.Expression.Binary.Indexed

/-! Expose the bytes saved for a pending operand. A numeric zero has
the canonical memory representation. A string saves its slot index. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Kraken.AArch64 (MachineData)
open Spec (Code Token Datum)

variable {s : CPU.State} {d : MachineData} {xs ys : Code} {n : Nat} {v : Datum} {st : Stack}

namespace Binary

open Spec.Expression (Infix)
open Interactive.Entry.Store (tag)
open Interactive.Entry.Packed renaming bytes → byteCount

variable {op : Infix} {zs : Code} {x : Token} {i : Nat} {word : Word}

def count : Datum → Nat
  | .num x => byteCount x.kind
  | .str _ => 1

def payload (v : Datum) (i : Word) : List UInt8 :=
  match v with
  | .num x => valueBytes (storageValue x)
  | .str _ => [CPU.byte i]

def saved (v : Datum) (i : Word) (op : Infix) :=
  payload v i ++ [(count v).toUInt8,byte op,level op]

def prior (st : Stack) (v : Datum) (i : Word) (n : Nat) (op : Infix) : Stack where
  bytes := st.bytes ++ (payload v i ++ [(count v).toUInt8,byte op])
  credit := st.credit + 31350
  floor := n
  sp := st.sp
  slots := st.slots
  caller := st.caller
  saved := match v with
    | .num _ => st.saved
    | .str text => (i,text)::st.saved

def save (st : Stack) (v : Datum) (i : Word) (n : Nat) (op : Infix) : Stack :=
  (prior st v i n op).push (level op)

theorem saved_bytes (st : Stack) (v : Datum) (i : Word) (n : Nat) (op : Infix) :
    (save st v i n op).bytes = st.bytes ++ saved v i op := by
  simp [save,prior,saved,Stack.push]

theorem sizes (v : Datum) (i : Word) :
    (payload v i).length = count v ∧ 1 ≤ count v ∧ count v ≤ 8 := by
  cases v with
  | str _ => simp [payload,count]
  | num x =>
    refine ⟨Interactive.Entry.Flow.Expression.payload_length x,?_⟩
    rw [count]
    cases x.kind <;> decide

theorem saved_length (v : Datum) (i : Word) (op : Infix) : (saved v i op).length = count v + 3 := by
  simp [saved,(sizes v i).1]

theorem width_byte (val : Returned s d v) : CPU.byte (s.get .X15) = (count v).toUInt8 := by
  cases val with
  | str tag _ => rw [tag];rfl
  | num h => rw [h.width_eq,count];cases Spec.Value.kind _ <;> rfl

theorem scope (st : Stack) (v : Datum) (i : Word) (n : Nat) (op : Infix) :
    Scope (save st v i n op) (rank op+1) :=
  .binary _ _ (range op)

theorem room (before : st.room zs) (first : Consumed zs xs) (second : Consumed xs ys) :
    (save st v word n op).room ys := by
  unfold Stack.room at *
  rw [saved_bytes,List.length_append,saved_length]
  have := first.shorter
  have := second.shorter
  have := (sizes v word).2
  omega

end Binary
end GWBasic.Proofs.Text.Expression
