import GWBasic.Proofs.Text.Scalar.Bank

namespace GWBasic.Proofs.Text.Scalar

open Core AArch64 Interactive
open Control (Active Tokens)
open Interactive.Entry (Frame located get_put compared_eq get_compared splitGas leading)
open Interactive.Entry.Flow (packed head size space_free)
open Interactive.Entry.Flow.Assignment (name)
open Kraken.AArch64 (MachineState XReg)
open Spec (Code spaces NumericType)
open Statement (Fragment Cursor)
open Expression (Input args rest Consumed Path PointerAt extendStep)
open Defaults (alpha letter)
open Control.Path (exec)
open Entry.Flow.Expression.Scalar (suffix)
open Entry.Packed (width)

variable {xs ys : Code} {r : Fragment} {i : Fin 26} {kind : NumericType} {b : UInt8}
  {s t : CPU.State} {pc dst : Int64} {gas last : Nat} {bs : List UInt8}

/-! Compute the scalar address in X19 and the value width in X15. A type suffix consumes one byte, otherwise the next character is read again by skipSpace. -/

abbrev writes : List XReg := [.X15,.X19,.X20]

private theorem locate (k : NumericType) (ix : s.get .X19 = .ofNat 64 i.val) (ch : s.get .X1 = CPU.widen b) :
    ∃ t, Frame s t writes ∧ t.get .X15 = width k ∧ t.get .X19 = .ofNat 64 (slot i k) ∧
      Path 6 (bank k) s (if k = .single ∧ b ≠ 33 then textpc%L.skipSpace else textpc%L.nextChar) t := by
  cases k with
  | integer =>
    have p := steps% L.integerSlot .. L.integerSlot_12 from s
    refine ⟨_,?_,?_,?_,p.extend (by decide)⟩
    · keep_registers
    · simp [get_put]; rfl
    · simp [get_put,ix,slot,BitVec.shiftLeft_eq_mul_twoPow,-BitVec.mul_twoPow_eq_shiftLeft,
        BitVec.ofNat_add,BitVec.ofNat_mul]
      all_goals rw [BitVec.mul_comm];rfl
  | double =>
    have p := steps% L.doubleSlot .. L.doubleSlot_8 from s
    refine ⟨_,?_,?_,?_,p.extend (by decide)⟩
    · keep_registers
    · simp [get_put]; rfl
    · simp [get_put,ix,slot,BitVec.shiftLeft_eq_mul_twoPow,-BitVec.mul_twoPow_eq_shiftLeft,
        BitVec.ofNat_add,BitVec.ofNat_mul]
      all_goals rw [BitVec.mul_comm];rfl
  | single =>
    have p := steps% L.scalar_48 .. L.scalar_64 from s
    have test : (s.get .X1 == 33) = true ↔ b = 33 := by
      rw [ch,beq_iff_eq]; exact Entry.Scan.byte_eq (v:=33)
    simp only [compared_eq,get_put,ite_true,ite_false,reduceCtorEq,test,true_and] at p ⊢
    by_cases bang : b = 33
    · rw [ite_eq_left bang] at p
      rw [ite_eq_right (not_not_intro bang)]
      refine ⟨_,?_,?_,?_,p.extend (by decide)⟩
      · keep_registers
      · simp [get_compared,get_put];rfl
      · simp [get_compared,get_put,ix,slot,BitVec.shiftLeft_eq_mul_twoPow,-BitVec.mul_twoPow_eq_shiftLeft,
          BitVec.ofNat_add,BitVec.ofNat_mul]
        all_goals rw [BitVec.mul_comm];rfl
    · rw [ite_eq_right bang] at p
      rw [ite_eq_left bang]
      refine ⟨_,?_,?_,?_,extendStep p (textstep%L.scalar_68 _)⟩
      · keep_registers
      · simp [get_compared,get_put];rfl
      · simp [get_compared,get_put,ix,slot,BitVec.shiftLeft_eq_mul_twoPow,-BitVec.mul_twoPow_eq_shiftLeft,
          BitVec.ofNat_add,BitVec.ofNat_mul]
        all_goals rw [BitVec.mul_comm];rfl

theorem layout (ix : s.get .X19 = .ofNat 64 i.val) (cur : Cursor last (packed xs) s) :
    let k := (suffix (head xs)).getD .single
    ∃ t, Frame s t writes ∧ t.get .X15 = width k ∧ t.get .X19 = .ofNat 64 (slot i k) ∧
      Path 10 textpc%L.scalar_32 s
        (if (suffix (head xs)).isSome then textpc%L.nextChar else textpc%L.skipSpace) t := by
  obtain ⟨a,fr,begin⟩ := select cur
  let k := (suffix (head xs)).getD .single
  obtain ⟨t,ft,w,p,end'⟩ := locate k ((fr.reg _ (by decide)).trans ix)
    ((fr.reg _ (by decide)).trans cur.head)
  have last : ∀ b : UInt8,
      (if (suffix b).getD .single = .single ∧ b ≠ 33 then (textpc%L.skipSpace : Int64) else textpc%L.nextChar) =
      (if (suffix b).isSome then textpc%L.nextChar else textpc%L.skipSpace) := by decide +kernel
  rw [← last]
  exact ⟨t,(fr.weaken (by decide)).trans ft,w,p,begin.add end'⟩

/-! Bound a scalar read by the bytes it actually consumes, so repeated targets in a single INPUT statement share the same instruction budget. -/

theorem following (tokens : Tokens xs) (cur : Cursor last (packed xs) s) :
    ∃ k t, k + 5*size (spaces (after xs)) ≤ 6 + 5*size xs ∧
      Frame s t Statement.Changes ∧ Cursor last (packed (spaces (after xs))) t ∧
      exec k (if (suffix (head xs)).isSome then textpc%L.nextChar else textpc%L.skipSpace) s =
        exec 0 (CPU.returnPC s .X30) t := by
  by_cases explicit : (suffix (head xs)).isSome
  · have cases' : ∀ b : UInt8, (suffix b).isSome → b = 37 ∨ b = 35 ∨ b = 33 := by decide +kernel
    obtain ⟨ys,e⟩ := Control.Path.symbol tokens (b:=head xs) rfl
      (by rcases cases' _ explicit with h|h|h <;> rw [h] <;> decide)
      (by rcases cases' _ explicit with h|h|h <;> rw [h] <;> decide)
    rw [after,ite_eq_left explicit,ite_eq_left explicit]
    generalize head xs = b at e
    subst xs
    obtain ⟨t,fr,ptr,run⟩ := Control.Path.nextChar
      (b:=(Char.ofNat b.toNat).toNat.toUInt8) (bs:=packed ys) cur 0
    rw [tokens.tail.bytes] at ptr
    refine ⟨_,t,?_,fr,ptr,run⟩
    change 0+5+leading (packed ys)*5+1+5*size (spaces ys) ≤ 6+5*(size ys+1)
    have := tokens.tail.length
    omega
  · have ptr : PointerAt last (packed xs) s := ⟨cur.fits,cur.size,cur.data,cur.ptr⟩
    obtain ⟨t,fr,atNext,run⟩ := ptr.skip 0
    rw [after,ite_eq_right explicit,ite_eq_right explicit]
    rw [tokens.bytes] at atNext
    exact ⟨_,t,by have := tokens.length;omega,fr,atNext,run⟩

theorem read (input : Input r xs) (cur : Cursor last (packed xs) s) (yes : alpha (head xs))
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.scalar
      (s.put .X30 dst.toUInt64.toBitVec))) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ n t ys i kind, n + 5*size ys ≤ 25 + 5*size xs ∧
      Frame s t regs ∧ Cursor last (packed ys) t ∧ Parsed r xs ys i kind ∧
      t.get .X19 = .ofNat 64 (slot i kind) ∧ t.get .X15 = width kind ∧
      exec n pc s = exec 0 dst t := by
  let a := s.put .X30 dst.toUInt64.toBitVec
  have fa : Frame s a [.X30] := Frame.refl.put (by decide)
  obtain ⟨b,fb,check⟩ := validate (Control.Reference.keep cur fa)
  rw [ite_eq_left yes] at check
  obtain ⟨i,ys,rfl,parsed⟩ := parse input yes
  obtain ⟨c,fc,cc,ix,step⟩ := index (((Control.Reference.keep cur fa).keep fb))
  obtain ⟨d,fd,w,p,last'⟩ := layout ix cc
  have fr : Frame a d changes := ((fb.weaken (by decide)).trans fc).trans (fd.weaken (by decide))
  obtain ⟨k,t,le,ft,ptr,run⟩ := following input.toTail.toTokens.tail (Control.Reference.keep cc fd)
  rw [fr.ret] at run
  have lr : CPU.returnPC a .X30 = dst := by unfold CPU.returnPC a;rw [get_put,ite_eq_left rfl]
  rw [lr] at run
  obtain ⟨j,bound,path⟩ := (((Path.step bl plain).add check).add step).add last'
  refine ⟨k+j,t,_,i,_,?_,((fa.weaken (by decide)).trans (fr.weaken (by decide))).trans (ft.weaken (by decide)),ptr,parsed,
    (ft.reg _ (by decide)).trans p,(ft.reg _ (by decide)).trans w,(path k).trans run⟩
  change _ ≤ 25 + 5*(size ys+1)
  omega

theorem reject (cur : Cursor last (packed xs) s) (bad : ¬ alpha (head xs))
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.scalar
      (s.put .X30 dst.toUInt64.toBitVec))) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t, Frame s t regs ∧ Path 5 pc s textpc%L.syntax t := by
  have fa : Frame s (s.put .X30 dst.toUInt64.toBitVec) [.X30] := Frame.refl.put (by decide)
  obtain ⟨b,fb,check⟩ := validate (Control.Reference.keep cur fa)
  rw [ite_eq_right bad] at check
  exact ⟨b,(fa.weaken (by decide)).trans (fb.weaken (by decide)),(Path.step bl plain).add check⟩

/-! Call the linked scalar routine and retain the untouched registers. Commas and equals signs delimit a one-letter target, even at the edge of a longer name. -/

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {need : Nat}

theorem Parsed.endOfStatement (h : Parsed r xs ys i kind) (done : Statement.delimiter (head ys)) :
    Screen.Aligned ys := by
  rcases h.edge with ok | ⟨c,cs,rfl,word⟩
  · exact ok
  have no : ∀ b : UInt8, Statement.delimiter b → ¬Spec.wordChar (Char.ofNat b.toNat) := by decide +kernel
  have bad := no c.toNat.toUInt8 done
  rw [Statement.char_code h.tail.ok] at bad
  exact False.elim (bad word)

theorem Parsed.punct {c : Char} (h : Parsed r xs (.char c :: ys) i kind)
    (test : Screen.punctuation c) :
    Input r (spaces ys) ∧ Consumed (.char c :: ys) (spaces ys) ∧
      args (.char c :: ys) = .char c :: args ys := by
  have a := h.edge.punct test
  obtain ⟨small,col,com,qt⟩ := (by decide +kernel : ∀ d ∈ "+-*/\\^=<>(),;$%#!".toList,
    d.toNat ≤ 126 ∧ d ≠ ':' ∧ d ≠ '\'' ∧ d ≠ '"') c (List.contains_iff_mem.mp test)
  have read := Defaults.consumed h.tail small col com qt
  have eq : args (.char c :: ys) = .char c :: args ys := read.high
  have rest' : rest ys = rest (.char c :: ys) :=
    (Expression.sameRest read.tail.toTokens).symm.trans read.next.symm
  exact ⟨⟨read.tail.spaced,a.spaces,space_free _⟩,
    Expression.consumedChar h.tail.toTokens (by rw [eq];simp) rest'
      (by rw [eq];simp [Record.unpackToken,Record.expandByte,small]),eq⟩

theorem call (h : Active w env shadow loc lines pc s m) (input : Input r xs)
    (cur : Cursor last (packed xs) s) (yes : alpha (head xs))
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.scalar
      (s.put .X30 dst.toUInt64.toBitVec))) (enough : need+25+5*size xs ≤ gas)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g t u ys i kind, need+5*size ys ≤ g ∧ Active w env shadow loc lines dst t u ∧
      Frame s t regs ∧ Cursor last (packed ys) t ∧ Parsed r xs ys i kind ∧
      t.get .X19 = .ofNat 64 (slot i kind) ∧ t.get .X15 = width kind ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨n,t,ys,i,kind,le,fr,ptr,parsed,pos,w,path⟩ := read input cur yes bl plain
  obtain ⟨g,rfl⟩ := splitGas gas n
  obtain ⟨u,last,eq⟩ := Control.Path.reach h fr path g
  exact ⟨g,t,u,ys,i,kind,by omega,last,fr,ptr,parsed,pos,w,eq⟩

theorem badName (h : Active w env shadow loc lines pc s m) (cur : Cursor last (packed xs) s)
    (bad : ¬ alpha (head xs)) (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.scalar
      (s.put .X30 dst.toUInt64.toBitVec))) (enough : need+5 ≤ gas)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g t u, need ≤ g ∧ Active w env shadow loc lines textpc%L.syntax t u ∧ Frame s t regs ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨t,fr,k,le,path⟩ := reject cur bad bl plain
  obtain ⟨g,rfl⟩ := splitGas gas k
  obtain ⟨u,last,eq⟩ := Control.Path.reach h fr (path 0) g
  rw [Nat.zero_add] at eq
  exact ⟨g,t,u,by omega,last,fr,eq⟩

end GWBasic.Proofs.Text.Scalar
