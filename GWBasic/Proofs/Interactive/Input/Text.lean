import GWBasic.Proofs.Interactive.Input.Ask
import GWBasic.Proofs.Interactive.Print.Quoted

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token spaces)
open Printing (chars Closing literal_bytes)
open Expression (nextCall nextRegs)

variable {m : CPU.State} {gas stop budget : Nat} {xs ys tail : Code} {x : Token}

verify_pc L.promptEnd .. L.promptEnd_28

variable {cs : List Char} {text : String} {i : Nat}

abbrev readRegs : List XReg := [.X0,.X5,.X27]

private def endPC (ys : Code) : Int64 := if ys = [] then pc%L.syntax else pc%L.promptSuffix

private theorem walk (buf : Buffer stop (chars cs ++ ys) m)
    (ptr : m.get .X5 = .ofNat 64 (address stop (chars cs ++ ys)))
    (no : '"' ∉ cs) (close : Closing ys tail) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+6+8*cs.length) pc%L.promptEnd m = exec g (endPC ys) t ∧
      Frame m t readRegs ∧ t.get .X5 = .ofNat 64 (address stop ys) := by
  induction cs generalizing m with
  | nil =>
    change Buffer stop ys m at buf
    change m.get .X5 = .ofNat 64 (address stop ys) at ptr
    change ∃ g t, gas ≤ g ∧ exec (gas+6) pc%L.promptEnd m = _ ∧ _
    execute_pc L.promptEnd .. L.promptEnd_12
    simp only [get_put,ite_true,ptr,read_put,small_mask buf.fits,buf.read]
    rcases close with ⟨rfl,rfl⟩ | rfl
    · rw [ite_eq_left (by simp [compared_eq,get_put]; rfl)]
      refine ⟨_,_,by omega,rfl,?_,?_⟩
      · keep_registers
      simp [get_put,get_compared,ptr]
    rw [ite_eq_right (by simp [compared_eq,get_put]; change ¬(34 : Word) = 0#64; decide)]
    execute_pc L.promptEnd_16 .. L.promptEnd_20
    rw [ite_eq_left (by simp [compared_eq,get_compared,get_put]; rfl)]
    refine ⟨_,_,by omega,rfl,?_,?_⟩
    · keep_registers
    simp [get_put,get_compared,ptr]
  | cons c cs ih =>
    let rest := chars cs ++ ys
    change Buffer stop (.char c :: rest) m at buf
    change m.get .X5 = .ofNat 64 (address stop (.char c :: rest)) at ptr
    have nz : CPU.widen (head (.char c :: rest)) ≠ 0 :=
      mt (Scan.byte_eq (v := 0)).mp (mt (head_zero buf.ok).mp (by simp))
    have ne : CPU.widen (head (.char c :: rest)) ≠ 34 := by
      intro eq
      have quote : Store.tag (.char c) = 34 := (Scan.byte_eq (v := 34)).mp eq
      have isQuote : Token.char c = .char '"' :=
        (tag_char (b := 34) buf.ok (by decide) (by decide)).mp quote
      exact no (by simp [Token.char.inj isQuote])
    let a := (m.put .X27 (mask (m.get .X5))).put .X0 (CPU.widen (head (.char c :: rest)))
    let b := compared (compared a .X0 0) .X0 34
    let u := b.put .X5 (b.get .X5+1)
    have fr : Frame m u readRegs := by unfold u b a; keep_registers
    have pos : u.get .X5 = .ofNat 64 (address stop rest) := by
      have step : address stop (.char c :: rest)+1 = address stop rest := buf.step
      simp only [u,b,a,get_compared,get_put,ite_true,reduceCtorEq,ite_false,ptr,
        show (1 : Word) = 1#64 from rfl,← BitVec.ofNat_add,step]
    obtain ⟨g,t,left,run,ft,last⟩ := ih (buf.tail.keep fr.mem) pos
      (fun h => no (List.mem_cons_of_mem _ h))
    refine ⟨g,t,left,?_,fr.trans ft,last⟩
    rw [List.length_cons,Nat.mul_succ,← Nat.add_assoc]
    execute_pc L.promptEnd .. L.promptEnd_12
    simp only [get_put,ite_true,ptr,read_put,small_mask buf.fits,buf.read]
    rw [ite_eq_right (by simp [compared_eq,get_put]; exact nz)]
    execute_pc L.promptEnd_16 .. L.promptEnd_20
    rw [ite_eq_right (by simp [compared_eq,get_compared,get_put]; exact ne)]
    execute_pc L.promptEnd_24 .. L.promptEnd_28
    unfold u b a at run
    rw [ptr,small_mask buf.fits] at run
    exact run

/-- The scan is bounded by the originating BASIC line, including when
the user omits the closing quote. -/
theorem scan (buf : Buffer stop (chars cs ++ ys) m)
    (ptr : m.get .X5 = .ofNat 64 (address stop (chars cs ++ ys)))
    (no : '"' ∉ cs) (close : Closing ys tail) (lo : budget+18400 ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.promptEnd m =
      exec g (if ys = [] then pc%L.syntax else pc%L.promptSuffix) t ∧
      Frame m t readRegs ∧ t.get .X5 = .ofNat 64 (address stop ys) := by
  have count := (literal_bytes (cs := cs) (buf.ok.sub (List.subset_append_left _ _))).2.2
  have len := buf.bound
  rw [size_append,count] at len
  obtain ⟨k,rfl⟩ : ∃ k, gas = k+6+8*cs.length := ⟨gas-(6+8*cs.length),by omega⟩
  obtain ⟨g,t,left,run,fr,val⟩ := walk buf ptr no close k
  exact ⟨g,t,by omega,run,fr,val⟩

theorem following (buf : Buffer stop (x :: xs) m)
    (ptr : m.get .X4 = .ofNat 64 (address stop (x :: xs)))
    (one : (tokenBytes x).length = 1) (pc : Int64) (lo : budget+11500 ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.nextChar (m.put .X30 pc.toUInt64.toBitVec) =
      exec g pc t ∧ Frame m t nextRegs ∧ Cursor stop (spaces xs) t := by
  have bound := buf.tail.bound
  have used : leading (packed xs) ≤ size xs := leading_le _
  obtain ⟨j,rfl⟩ : ∃ j, gas = j+5+leading (packed xs)*5+1 :=
    ⟨gas-(6+leading (packed xs)*5),by omega⟩
  obtain ⟨t,run,fr,next⟩ := nextCall buf ptr one pc j
  exact ⟨j,t,by omega,run,fr,next⟩

theorem quotedPrompt (buf : Buffer stop (chars cs ++ ys) m)
    (first : m.get .X3 = .ofNat 64 (address stop (chars cs ++ ys)))
    (last : m.get .X5 = .ofNat 64 (address stop ys)) (q : Bool)
    (marker : m.get .X6 = if q then 59 else 44) :
    Prompt m (Spec.expand (chars cs) ++ if q then "? " else "") := by
  have pos : address stop (chars cs ++ ys) + size (chars cs) = address stop ys := by
    have len := buf.lo
    rw [size_append] at len
    unfold address; rw [size_append]; omega
  have room := (buf.suffix (List.suffix_append (chars cs) ys)).fits
  have start := buf.lo
  have bytes := buf.bytes
  rw [packed,List.flatMap_append,List.append_assoc] at bytes
  have encodedText := (literal_bytes (cs := cs) (buf.ok.sub (List.subset_append_left _ _))).1
  refine ⟨_,packed (chars cs),q,.inr ?_,?_,(bytesAt.append.mp bytes).1,first,?_,marker,?_⟩
  · unfold address; omega
  · exact pos ▸ room
  · rw [← pos] at last; exact last
  rw [encoded_append,encodedText]
  cases q <;> rfl

end GWBasic.Proofs.Interactive.Entry.Flow.Input
