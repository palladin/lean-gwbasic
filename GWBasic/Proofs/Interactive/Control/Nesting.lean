import GWBasic.Proofs.Interactive.Control.SkipToken
import GWBasic.Proofs.Interactive.Control.TakeArm

namespace GWBasic.Proofs.Interactive.Entry.Flow.Conditional

open GWBasic.Core GWBasic.AArch64
open Spec (Code Token Keyword spaces)

variable {m : CPU.State} {stop n : Nat} {xs : Code} {x : Token}

/-- The scan counts keyword tokens, including IFs inside an unselected
arm. An ELSE at depth zero terminates this particular scan. -/
def depth (n : Nat) (x : Token) :=
  if x = .keyword .branch then n+1 else if x = .keyword .otherwise then n-1 else n

def found (n : Nat) (x : Token) : Prop := x = .keyword .otherwise ∧ n = 0

instance (n : Nat) (x : Token) : Decidable (found n x) := by unfold found; infer_instance

theorem alternative_cons (n : Nat) (x : Token) (xs : Code) :
    Spec.alternative n (x :: xs) =
      if found n x then spaces xs else Spec.alternative (depth n x) xs := by
  cases n <;> cases x <;> first | rfl | (rename_i k; cases k <;> rfl)

theorem depth_le (n : Nat) (x : Token) : depth n x ≤ n+1 := by
  unfold depth
  split
  · omega
  split <;> omega

verify_pc L.findElse .. L.elseArm

private theorem compare (cur : Cursor stop (x :: xs) m) (key : Keyword) :
    m.get .X1 = CPU.widen (keywordByte key) ↔ x = .keyword key := by
  rw [cur.val,head_cons,Scan.byte_eq,tag_keyword cur.ok]

theorem nesting (cur : Cursor stop (x :: xs) m) (count : m.get .X6 = .ofNat 64 n)
    (bound : n ≤ 65535) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+10) pc%L.findElse m =
      exec g (if found n x then pc%L.elseArm else pc%L.skipArm) t ∧
      Frame m t [.X6] ∧ t.get .X6 = .ofNat 64 (depth n x) := by
  have nz : m.get .X1 ≠ 0 := by
    rw [cur.val,head_cons]
    exact mt (Scan.byte_eq (v := 0)).mp (Store.tag_ok cur.ok).1
  have start : m.get .X1 = 139 ↔ x = .keyword .branch := compare cur .branch
  have finish : m.get .X1 = 161 ↔ x = .keyword .otherwise := compare cur .otherwise
  execute_pc L.findElse .. L.findElse_4
  rw [ite_eq_right (by simp [compared_eq]; exact nz)]
  execute_pc L.findElse_8 .. L.findElse_12
  by_cases a : x = .keyword .branch
  · subst x
    rw [ite_eq_right (by simp [compared_eq,get_compared,start.mpr rfl])]
    execute_pc L.findElse_16 .. L.testElse_4
    rw [ite_eq_left (by simp [compared_eq,get_put,get_compared,start.mpr rfl]),ite_eq_right (by simp [found] : ¬found n (.keyword .branch))]
    refine ⟨_,_,by omega,rfl,?_,?_⟩
    · keep_registers
    simp [get_put,get_compared,count,depth,BitVec.ofNat_add]
  rw [ite_eq_left (by simp [compared_eq,get_compared]; exact mt start.mp a)]
  execute_pc L.testElse .. L.testElse_4
  by_cases b : x = .keyword .otherwise
  · subst x
    rw [ite_eq_right (by simp [compared_eq,get_compared,finish.mpr rfl])]
    execute_pc L.testElse_8 .. L.testElse_12
    cases n with
    | zero =>
      rw [ite_eq_left (by simp [compared_eq,get_compared,count]),ite_eq_left (by decide : found 0 (.keyword .otherwise))]
      refine ⟨_,_,by omega,rfl,?_,?_⟩
      · keep_registers
      simp [get_compared,count,depth]
    | succ n =>
      have nz' : m.get .X6 ≠ 0 := by
        rw [count,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        change n+1 ≠ 0
        omega
      rw [ite_eq_right (by simp [compared_eq,get_compared]; exact nz'),
        ite_eq_right (by simp [found] : ¬found (n+1) (.keyword .otherwise))]
      execute_pc L.testElse_16 .. L.testElse_16
      refine ⟨_,_,by omega,rfl,?_,?_⟩
      · keep_registers
      simp [get_put,get_compared,count,depth,BitVec.ofNat_add,BitVec.add_sub_cancel]
  rw [ite_eq_left (by simp [compared_eq,get_compared]; exact mt finish.mp b),
    ite_eq_right (by simp [found,b] : ¬found n x)]
  refine ⟨_,_,by omega,rfl,?_,?_⟩
  · keep_registers
  simp [get_compared,count,depth,a,b]

end GWBasic.Proofs.Interactive.Entry.Flow.Conditional
