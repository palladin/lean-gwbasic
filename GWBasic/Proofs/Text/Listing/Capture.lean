import GWBasic.Proofs.Text.Bridge

/-! EDIT diverts a listing into the keyboard buffer. At capacity the
printer keeps running but subsequent bytes have no terminal effect. -/

namespace GWBasic.Proofs.Text.Block

open Core AArch64 ImageIndex
open Kraken.AArch64 (MachineState)

variable {region : Region} {s : CPU.State} {m : MachineState} {g left : Nat}
  {dst : CPU.State} {bs : List UInt8}

private def recording (g : Nat) (buf : Array UInt8) (m : MachineState) :=
  advance (Console.transition .terminal code poll) accept State.running
    (fun t => {t with pc := offset 1}) Console.supply g (some buf) m

private theorem record_eq (g : Nat) (buf : Array UInt8) (m : MachineState) :
    Console.cycle .terminal g (.running (some buf) m) = recording g buf m := by
  unfold Console.cycle
  rw [linked]
  rfl

private def Recorded (r : Region) (g : Nat) (s : CPU.State) (m : MachineState)
    (left : Nat) (dst : CPU.State) (bs : List UInt8) (buf : Array UInt8) : Prop :=
  ∃ u, Represents dst u ∧ CPU.PreservesUpper m.data u.data ∧ Kept r s dst ∧
    recording g buf m = let kept := bs.take (capacity - buf.size)
      output kept (recording left (buf ++ kept.toArray) u)

private theorem boundary (rep : Represents s m)
    (eq : stop g s = output bs (stop left dst)) (buf : Array UInt8) :
    Recorded region g s m left dst bs buf := by
  cases bs with
  | cons => contradiction
  | nil =>
    change stop g s = stop left dst at eq
    simp [stop] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨_,rep,.refl _,.refl _ _,by simp [output]⟩

private theorem record (rep : Represents s m)
    (path : run region g s = output bs (stop left dst)) (buf : Array UInt8) :
    Recorded region g s m left dst bs buf := by
  induction g generalizing s m bs buf with
  | zero => exact boundary rep path buf
  | succ g ih =>
    rw [run] at path
    split at path
    · exact boundary rep path buf
    rename_i continues
    have ne : s.pc ≠ pollPC := by
      intro h
      exact continues (by simp [h])
    split at path
    · rename_i u action
      split at path
      · rename_i saved
        obtain ⟨v, actual, next, frame⟩ := single rep ne action
        obtain ⟨t, endrep, kept, low, eq⟩ := ih next path buf
        refine ⟨t, endrep, frame.trans kept, saved.trans low, ?_⟩
        rw [recording, advance, actual]
        exact eq
      · exact boundary rep path buf
    · rename_i b u action
      split at path
      · rename_i saved
        obtain ⟨v, actual, next, frame⟩ := single rep ne action
        cases bs with
        | nil => contradiction
        | cons a bs =>
          change Freer.impure (.writeByte b) _ =
            .impure (.writeByte a) (fun _ => output bs (stop left dst)) at path
          obtain ⟨_, op, k⟩ := Freer.impure.inj path
          have same : b = a := by cases (eq_of_heq op); rfl
          subst a
          have rest : run region g u = output bs (stop left dst) := congrFun (eq_of_heq k) ()
          by_cases full : capacity ≤ buf.size
          · obtain ⟨t, endrep, kept, low, eq⟩ := ih next rest buf
            refine ⟨t, endrep, frame.trans kept, saved.trans low, ?_⟩
            rw [recording, advance, actual]
            simp [full,Nat.sub_eq_zero_of_le full,output] at eq ⊢
            exact eq
          · obtain ⟨t, endrep, kept, low, eq⟩ := ih next rest (buf.push b)
            refine ⟨t, endrep, frame.trans kept, saved.trans low, ?_⟩
            have len : capacity - buf.size = capacity - (buf.size + 1) + 1 := by omega
            rw [recording, advance, actual]
            simp only [Option.any_some, decide_eq_true_eq, ge_iff_le, full, ite_false, Option.map_some,
              len, List.take_succ_cons, output, List.foldr_cons]
            simp only [Array.size_push] at eq
            unfold recording at eq
            rw [eq]
            simp [-Array.append_singleton,Array.push_eq_append,output,recording]
      · exact boundary rep path buf
    · exact boundary rep path buf

/-- A silent path leaves an existing edit buffer untouched. -/
theorem reachesCaptured (rep : Represents s m) (buf : Array UInt8)
    (path : run region g s = stop left dst) :
    ∃ u, Represents dst u ∧ CPU.PreservesUpper m.data u.data ∧ Kept region s dst ∧
      Console.cycle .terminal g (.running (some buf) m) =
        Console.cycle .terminal left (.running (some buf) u) := by
  obtain ⟨u,final,kept,low,eq⟩ := record (bs := []) rep path buf
  refine ⟨u,final,kept,low,?_⟩
  rw [record_eq,record_eq]
  simpa [output] using eq

theorem captures (rep : Represents s m)
    (path : run region g s = output bs (stop left dst)) :
    ∃ u, Represents dst u ∧ CPU.PreservesUpper m.data u.data ∧ Kept region s dst ∧
      Console.cycle .terminal g (.running (some #[]) m) =
        output (bs.take capacity)
          (Console.cycle .terminal left (.running (some (bs.take capacity).toArray) u)) := by
  obtain ⟨u,final,kept,low,eq⟩ := record rep path #[]
  refine ⟨u,final,kept,low,?_⟩
  rw [record_eq,record_eq]
  simpa using eq

end GWBasic.Proofs.Text.Block
