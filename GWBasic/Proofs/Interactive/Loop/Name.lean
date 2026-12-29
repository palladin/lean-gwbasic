import GWBasic.Proofs.Interactive.Assignment.Memory
import GWBasic.Proofs.Interactive.Control.Character

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Spec (Code Token Keyword NumericType)
open Packed Arithmetic
open Expression
open Scalar (letter)
open Assignment (name)

variable {m t : CPU.State} {gas stop budget : Nat} {xs : Code} {x : Token} {k : Keyword} {i : Nat}
  {j : Fin 26} {kind : NumericType}

def arguments (xs : Code) := (Spec.variable? xs).map Prod.snd |>.getD xs
def mismatch (xs : Code) (x : Spec.Variable) := ((Spec.variable? xs).map Prod.fst).any (· != x)

theorem noName (cur : Cursor stop xs m) (shape : Reach xs) (bad : ¬letter (head xs)) :
    Spec.variable? xs = none := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases x with
    | char ch =>
      have no := mt (Scalar.nameTest cur).mpr bad
      have alpha := mt (upperChar (shape.shape.char rfl)).mp no
      simp [Spec.variable?,alpha]
    | _ => rfl

theorem scalar (cur : Cursor stop xs m) (src : Reach xs) (valid : letter (head xs))
    (pc : Int64) (lo : budget+6*size xs+24 ≤ gas) :
    ∃ g t ys k, ∃ i : Fin 26, budget+6*size ys ≤ g ∧
      exec gas pc%L.scalar (m.put .X30 pc.toUInt64.toBitVec) = exec g pc t ∧
      Frame m t (.X30 :: Scalar.regs) ∧ Cursor stop ys t ∧
      Spec.variable? xs = some (name i k,ys) ∧ Reach ys ∧ t.get .X19 = .ofNat 64 (slot i k) := by
  have eq := valid
  unfold letter at eq
  obtain ⟨tail,e⟩ := (head_char (b := head xs) cur.ok (by omega) (by omega)).mp rfl
  generalize head xs = b at valid e
  subst xs
  have upper : 65 ≤ (Char.ofNat b.toNat).toNat ∧ (Char.ofNat b.toNat).toNat < 91 := by
    rw [Reader.char_code]; exact valid
  rw [size_cons,show (tokenBytes (.char (Char.ofNat b.toNat))).length = 1 from rfl] at lo
  obtain ⟨k,rfl⟩ : ∃ k, gas = k+6*size tail+24 := ⟨gas-(6*size tail+24),by omega⟩
  obtain ⟨g,t,ys,kind,i,left,run,fr,next,sp,ch,_,pos⟩ := Scalar.call cur src upper pc k
  refine ⟨g,t,ys,kind,i,by omega,run,fr,next,?_,sp.shape,pos⟩
  rw [Spec.variable?,ite_eq_left ((upperChar (src.shape.char rfl)).mpr upper),sp.whole,ch]; rfl

private theorem slotEq {i j : Fin 26} {k d : NumericType} :
    (BitVec.ofNat 64 (slot i k) = BitVec.ofNat 64 (slot j d)) ↔ name i k = name j d := by
  have code : ∀ i : Fin 26, (Char.ofNat (65+i.val)).toNat = 65+i.val := by decide +kernel
  simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat,name,Spec.Variable.mk.injEq]
  constructor
  · intro eq
    cases k <;> cases d <;> simp [slot] at eq ⊢ <;> (try omega)
    all_goals rw [show i.val = j.val by omega]
  rintro ⟨same,rfl⟩
  have num := congrArg Char.toNat same
  rw [code,code] at num
  rw [Fin.ext (show i.val = j.val by omega)]

verify_pc L.matchingNext_36 .. L.matchingNext_60
verify_pc L.nextCounter_8 .. L.nextCounter_32

def letters (dst : Int64) : List Test.Case := [⟨.lt,65,dst⟩,⟨.ge,91,dst⟩]

structure Site (pc dst : Int64) where
  enter : Int64
  check : Int64
  tests : Test.Chain .X1 enter pc (letters dst)
  call : ∀ gas s, exec (gas+1) enter s = exec gas pc%L.scalar (s.put .X30 check.toUInt64.toBitVec)
  compare : ∀ gas s, exec (gas+2) check s =
    exec gas (if s.get .X19 = s.get .X2 then dst else pc%L.noFor) (compared s .X19 (s.get .X2))

def matching : Site pc%L.matchingNext_36 pc%L.initCounter :=
  ⟨pc%L.matchingNext_52,pc%L.matchingNext_56,by test_chain L.matchingNext_36 to L.matchingNext_52,
    fun _ _ => more (step%L.matchingNext_52 _), by
      intro g s
      execute_pc L.matchingNext_56 .. L.matchingNext_60
      simp [BitVec.shiftLeft_zero,compared_eq]⟩

def checking : Site pc%L.nextCounter_8 pc%L.increment :=
  ⟨pc%L.nextCounter_24,pc%L.nextCounter_28,by test_chain L.nextCounter_8 to L.nextCounter_24,
    fun _ _ => more (step%L.nextCounter_24 _), by
      intro g s
      execute_pc L.nextCounter_28 .. L.nextCounter_32
      simp [BitVec.shiftLeft_zero,compared_eq]⟩

private theorem select (enter dst : Int64) (b : UInt8) :
    Test.select enter (CPU.widen b) (letters dst) = if letter b then enter else dst := by
  have cmp (c : UInt8) : CPU.widen c ≤ CPU.widen b ↔ c.toNat ≤ b.toNat := by
    simp [BitVec.le_def,CPU.widen]
  have low : 65 ≤ CPU.widen b ↔ 65 ≤ b.toNat := cmp 65
  have high : 91 ≤ CPU.widen b ↔ 91 ≤ b.toNat := cmp 91
  simp only [Test.select,Test.Case.holds,letters,Bool.not_eq_true',decide_eq_false_iff_not,
    decide_eq_true_eq,low,high,letter]
  split <;> split <;> try split
  all_goals first | rfl | omega

theorem Site.run {pc dst} (site : Site pc dst) (cur : Cursor stop xs m)
    (src : Reach xs) (pos : m.get .X2 = .ofNat 64 (slot j kind))
    (lo : budget+13801 ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc m = exec g
      (if mismatch xs (name j kind) then pc%L.noFor else dst) t ∧
      Frame m t (.X30 :: Scalar.regs) ∧ Cursor stop (arguments xs) t ∧ Reach (arguments xs) := by
  obtain ⟨l,rfl⟩ := splitGas gas 4
  obtain ⟨g,u,left,step,fu,cu⟩ := cur.tests site.tests l
  rw [select] at step
  change exec (l+4) _ _ = _ at step
  rw [step]
  by_cases valid : letter (head xs)
  · rw [ite_eq_left valid]
    obtain ⟨k,rfl⟩ := splitGas g 1
    have := cur.bound
    obtain ⟨q,t,ys,d,i,low,call,ft,next,parsed,shape,val⟩ :=
      scalar cu src valid site.check (by omega : budget+2+6*size xs+24 ≤ k)
    obtain ⟨r,rfl⟩ := splitGas q 2
    have fr := (fu.weaken (by decide)).trans ft
    rw [site.call,call,site.compare,arguments,mismatch,parsed]
    simp only [val,fr.reg .X2 (by decide),pos,slotEq]
    refine ⟨r,compared t .X19 (.ofNat 64 (slot j kind)),by omega,?_,fr.cmp,next.keep (Frame.refl (rs := [])).cmp,shape⟩
    simp
  rw [ite_eq_right valid,arguments,mismatch,noName cur src valid]
  exact ⟨g,u,by omega,rfl,fu.weaken (by decide),cu,src⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
