import GWBasic.Proofs.Interactive.Input.Based

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Spec (Code Token spaces)
open Packed
open Expression (Init numericPC)
open Expression.Radix (Acc)

variable {m : CPU.State} {gas stop budget : Nat} {xs : Code} {x : Token} {sign : Bool}

def atom (neg : Bool) : Code → Field
  | [] => some (.integer 0,[])
  | .char ',' :: tail => some (.integer 0,.char ',' :: tail)
  | .char '.' :: tail => some (signed neg (.single ⟨0⟩), spaces tail)
  | .numeric v :: tail => some (signed neg v, spaces tail)
  | .octal :: tail => literal .octal 0 tail
  | .hex :: tail => literal .hex 0 tail
  | _ => none

verify_pc L.inputRadix .. L.inputRadix_12
verify_pc L.fieldAtom .. L.fieldAtom_80

private theorem based (cur : At stop (x::xs) m) (init : Init m) (pass : passId m)
    (pos : m.get .X5 = 0) (which : x = .hex ∨ x = .octal)
    (lo : budget+cost (x::xs)+450 ≤ gas) :
    Reading budget stop m (atom false (x::xs)) (exec gas pc%L.inputRadix m) := by
  obtain ⟨k,rfl⟩ := splitGas gas 3
  let a := compared (m.put .X8 8) .X1 12
  have fa : Frame m a [.X8] := (Frame.refl.put (by decide)).cmp
  execute_pc L.inputRadix .. L.inputRadix_8
  rcases which with rfl | rfl
  · rw [ite_eq_right (by simp only [compared_eq,get_put,reduceCtorEq,ite_false,cur.val,head_cons]; decide)]
    obtain ⟨j,rfl⟩ := splitGas k 1
    rw [more (step%L.inputRadix_12 _)]
    let b := a.put .X8 16
    have fb : Frame m b [.X8] := fa.put (by decide)
    have acc : Acc .hex 0 b :=
      ⟨fun _ => by simp [b,get_put]; rfl,(fb.reg _ (by decide)).trans init.kind,
       (fb.reg _ (by decide)).trans init.sign,(fb.reg _ (by decide)).trans init.value⟩
    exact (digits _ (Nat.le_refl _) (cur.keep fb) rfl acc (by decide) (by decide)
      (passKeep pass fb) ((fb.reg _ (by decide)).trans pos)
      (by omega : budget+cost (.hex::xs)+390 ≤ j)).before rfl fb
  · rw [ite_eq_left (by simp only [compared_eq,get_put,reduceCtorEq,ite_false,cur.val,head_cons]; decide)]
    have acc : Acc .octal 0 a :=
      ⟨fun _ => by simp [a,get_compared,get_put]; rfl,(fa.reg _ (by decide)).trans init.kind,
       (fa.reg _ (by decide)).trans init.sign,(fa.reg _ (by decide)).trans init.value⟩
    exact (digits _ (Nat.le_refl _) (cur.keep fa) rfl acc (by decide) (by decide)
      (passKeep pass fa) ((fa.reg _ (by decide)).trans pos)
      (by omega : budget+cost (.octal::xs)+390 ≤ k)).before rfl fa

private def tests : List Test.Case :=
  [⟨.eq,0,pc%L.inputMagnitude⟩,⟨.eq,44,pc%L.inputMagnitude⟩,
   ⟨.eq,11,pc%L.inputRadix⟩,⟨.eq,12,pc%L.inputRadix⟩,
   ⟨.eq,28,pc%L.loadNumber⟩,⟨.eq,29,pc%L.singleToken⟩,
   ⟨.eq,31,pc%L.doubleToken⟩,⟨.eq,46,pc%L.barePoint⟩]

private def entry (xs : Code) :=
  Test.select pc%L.fieldAtom_80 (CPU.widen (head xs)) tests

private theorem blank (cur : At stop xs m) (init : Init m) (pass : passId m)
    (neg : m.get .X5 = if sign then 1 else 0) (lo : budget+cost xs+450 ≤ gas) :
    Reading budget stop m (some (.integer 0,xs)) (exec gas pc%L.inputMagnitude m) := by
  have zero : Holds m (.integer 0) := ⟨init.sign,init.kind,by rw [init.value]; rfl⟩
  obtain ⟨g,t,left,run,fr,val⟩ :=
    magnitude pass zero neg (by omega : budget+cost xs+375 ≤ gas)
  have eq : signed sign (.integer 0) = .integer 0 := by cases sign <;> rfl
  rw [eq] at val
  exact .done left run (fr.weaken (by decide)) rfl (cur.keep fr) val

private theorem reject (m : CPU.State) (lo : budget+1 ≤ gas) :
    Reading budget stop m none (exec gas pc%L.fieldAtom_80 m) := by
  obtain ⟨k,rfl⟩ := splitGas gas 1
  exact .bad (by omega) (more (step%L.fieldAtom_80 _)) Frame.refl noneBad

def radix (xs : Code) := xs.head? == some .hex || xs.head? == some .octal

private theorem select (cur : At stop xs m) (init : Init m) (pass : passId m)
    (neg : m.get .X5 = if sign then 1 else 0) (unsigned : radix xs → sign = false)
    (lo : budget+cost xs+450 ≤ gas) :
    Reading budget stop m (atom sign xs) (exec gas (entry xs) m) := by
  cases xs with
  | nil => exact blank cur init pass neg lo
  | cons x xs =>
    have plain : ∀ b : UInt8, 32 ≤ b.toNat → Test.select pc%L.fieldAtom_80 (CPU.widen b) tests =
        if b = 44 then pc%L.inputMagnitude else if b = 46 then pc%L.barePoint else pc%L.fieldAtom_80 :=
      by decide +kernel
    cases x with
    | numeric v =>
      have pc : entry (.numeric v :: xs) = numericPC v.kind := by
        unfold entry; rw [head_cons]; cases v <;> rfl
      rw [pc]
      exact numeric cur init pass neg lo
    | hex | octal =>
      have signEq := unsigned rfl
      subst sign
      unfold entry; rw [head_cons]
      exact based cur init pass neg (by simp) lo
    | keyword k =>
      have high := high_keyword k
      change 128 ≤ (Store.tag (.keyword k)).toNat at high
      unfold entry
      rw [head_cons,plain _ (by omega),ite_eq_right (by intro h; rw [h] at high; contradiction),
        ite_eq_right (by intro h; rw [h] at high; contradiction)]
      exact reject m (by omega)
    | char c =>
      have low := (cur.ok c (by simp)).1
      have eq : (Store.tag (.char c)).toNat = c.toNat := Store.printable_byte (cur.ok c (by simp))
      unfold entry
      rw [head_cons,plain _ (by omega)]
      by_cases comma : c = ','
      · subst c; rw [ite_eq_left (by decide)]; exact blank cur init pass neg lo
      have nc : Store.tag (.char c) ≠ 44 := by
        intro e; rw [e] at eq; exact comma (by rw [← Char.ofNat_toNat c,← eq]; rfl)
      rw [ite_eq_right nc]
      by_cases dot : c = '.'
      · subst c; rw [ite_eq_left (by decide)]; exact point cur init pass neg lo
      have nd : Store.tag (.char c) ≠ 46 := by
        intro e; rw [e] at eq; exact dot (by rw [← Char.ofNat_toNat c,← eq]; rfl)
      rw [ite_eq_right nd,atom] <;> first | exact reject m (by omega) | simp_all

theorem readAtom (cur : At stop xs m) (pass : passId m)
    (neg : m.get .X5 = if sign then 1 else 0) (unsigned : radix xs → sign = false)
    (lo : budget+cost xs+470 ≤ gas) :
    Reading budget stop m (atom sign xs) (exec gas pc%L.fieldAtom m) := by
  have chain : Test.Chain .X1 pc%L.fieldAtom_80 pc%L.fieldAtom_16 tests := by
    test_chain L.fieldAtom_16 to L.fieldAtom_80
  obtain ⟨k,rfl⟩ := splitGas gas 4
  obtain ⟨j,rfl⟩ := splitGas k 16
  let a := (((m.put .X15 2).put .X14 0).put .X17 0).put .X23 0
  have fa : Frame m a [.X15,.X14,.X17,.X23] := by unfold a; keep_registers
  obtain ⟨g,t,left,ft,run⟩ := chain.run a j
  have f := fa.trans (ft.weaken (by decide))
  have init : Init t := by
    constructor <;> rw [ft.reg _ (by decide)] <;> simp [a,get_put]
  rw [fa.reg _ (by decide),cur.val] at run
  execute_pc L.fieldAtom .. L.fieldAtom_12
  exact (select (cur.keep f) init (passKeep pass f) ((f.reg _ (by decide)).trans neg) unsigned
    (by omega : budget+cost xs+450 ≤ g)).before run f

end GWBasic.Proofs.Interactive.Entry.Flow.Input
