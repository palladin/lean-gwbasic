import GWBasic.Proofs.Text.NumericInput.Atom
import GWBasic.Proofs.Text.NumericInput.Targets
import GWBasic.Proofs.Interactive.Input.Separators

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed size head)
open Spec (Code spaces Value)
open Record (unpack)
open Core
open Entry (Frame get_put get_compared compared compared_eq located leading)
open Entry.Flow.Input (passId passKeep Field noneBad)
open Statement (Cursor)
open Control.Reference (keep)
open Expression (Path extendStep)
open Control.Path (exec more nextRegs)

variable {xs ys zs : Code} {c : Char} {v : Value} {s t : CPU.State} {b : UInt8} {last n : Nat}
  {pc dst next : Int64} {neg : Bool} {field : Field}

/-! The field reader accepts optional signs on numeric literals. A sign immediately before a radix prefix requests a new row. -/

section
open Entry.Flow.Input (unsignedSpec signedSpec testRadix)
open Entry.Flow (head_char)

verify_text L.inputField_40 .. L.fieldSign_16

private def signTests : List Entry.Test.Case :=
  [⟨.eq,11,textpc%L.redoInput⟩,⟨.eq,12,textpc%L.redoInput⟩]

private theorem signChecks : Entry.Test.Checks exec .X1 textpc%L.fieldAtom textpc%L.fieldSign_4 signTests := by
  text_chain L.fieldSign_4 to L.fieldAtom

private theorem afterSign (h : Normalized (.char c::xs)) (cur : Cursor last (packed (.char c::xs)) s)
    (pass : passId s) (flag : s.get .X5 = if neg then 1 else 0)
    (which : c = if neg then '-' else '+') :
    Reading (470 + cost (.char c::xs)) last textpc%L.fieldSign s (Spec.field (unpack (.char c::xs))) := by
  have tail := h.punct (by rw [which];cases neg <;> decide)
  have read : spaces (unpack (.char c::xs)) = .char c :: unpack xs := by
    rw [h.source,which];cases neg <;> rfl
  rw [signedSpec read which,tail.source]
  obtain ⟨a,step,fa,atA⟩ := advance (dst:=textpc%L.fieldSign_4) (b:=c.toNat.toUInt8) tail cur
    (textstep%L.fieldSign s)
  obtain ⟨t,ft,run⟩ := Path.test signChecks a
  have eq : ∀ b : UInt8, Entry.Test.select textpc%L.fieldAtom (CPU.widen b) signTests =
      (if b = 11 ∨ b = 12 then textpc%L.redoInput else textpc%L.fieldAtom) := by decide +kernel
  change Path 4 _ _ (Entry.Test.select _ _ signTests) _ at run
  simp only [atA.head,show (packed xs).headD 0 = head xs by rfl,eq,←tail.tokens.symbol 11,
    ←tail.tokens.symbol 12,testRadix tail.tokens.ascii] at run
  have f := fa.trans (ft.weaken (by decide))
  split
  · rename_i yes
    rw [ite_eq_left yes] at run
    exact .bad ((step.add run).extend (by omega)) (f.weaken (by decide)) noneBad
  · rename_i no
    rw [ite_eq_right no] at run
    exact (readAtom tail (atA.keep ft) (passKeep pass f) ((f.reg _ (by decide)).trans flag)
      (fun r => False.elim (no r))).before (step.add run) f (by have := cost_tail (.char c) xs;omega)

theorem readField (h : Normalized xs) (cur : Cursor last (packed xs) s) (pass : passId s) :
    Reading (476 + cost xs) last textpc%L.inputField_40 s (Spec.field (unpack xs)) := by
  let a := compared (s.put .X5 0) .X1 43
  have fa : Frame s a [.X5] := (Frame.refl.put (by decide)).cmp
  have first : a.equal = true ↔ head xs = 43 := by
    simp only [a,compared_eq,get_put,reduceCtorEq,ite_false,cur.head,beq_iff_eq]
    exact Entry.Scan.byte_eq (b:=head xs) (v:=43)
  have check := steps% L.inputField_40 .. L.inputField_48 from s
  by_cases plus : head xs = 43
  · rw [ite_eq_left (first.mpr plus)] at check
    obtain ⟨ys,rfl⟩ := Control.Path.symbol h.tokens plus
    exact (afterSign (neg:=false) (c:=Char.ofNat (43:UInt8).toNat) h (keep cur fa) (passKeep pass fa)
      (by simp [a,get_compared,get_put]) rfl).before check fa (by omega)
  rw [ite_eq_right (mt first.mp plus)] at check
  let b := compared a .X1 45
  have fb : Frame s b [.X5] := fa.cmp
  have second : b.equal = true ↔ head xs = 45 := by
    simp only [b,compared_eq,fa.reg .X1 (by decide),cur.head,beq_iff_eq]
    exact Entry.Scan.byte_eq (b:=head xs) (v:=45)
  have test := steps% L.inputField_52 .. L.inputField_56 from a
  by_cases minus : head xs = 45
  · have no : ¬(!b.equal) = true := by rw [second.mpr minus];decide
    rw [ite_eq_right no] at test
    have take := extendStep (check.add test) (textstep%L.inputField_60 b)
    have fc : Frame s (b.put .X5 1) [.X5] := fb.put (by decide)
    obtain ⟨ys,rfl⟩ := Control.Path.symbol h.tokens minus
    exact (afterSign (neg:=true) (c:=Char.ofNat (45:UInt8).toNat) h (keep cur fc) (passKeep pass fc)
      (by simp [get_put]) rfl).before take fc (by omega)
  have yes : (!b.equal) = true := by simp [Bool.eq_false_iff,second,minus]
  rw [ite_eq_left yes] at test
  have plain := mt (h.tokens.symbol 43).mp plus
  have pos := mt (h.tokens.symbol 45).mp minus
  rw [head_char (b:=43) h.tokens.ascii (by decide) (by decide)] at plain
  rw [head_char (b:=45) h.tokens.ascii (by decide) (by decide)] at pos
  rw [unsignedSpec (by rw [h.source];exact plain) (by rw [h.source];exact pos),h.source]
  exact (readAtom (neg:=false) h (keep cur fb) (passKeep pass fb)
    (by simp [b,a,get_compared,get_put]) (fun _ => rfl)).before (check.add test) fb (by omega)

end

/-! Each pass walks the same validated target list. Reading a target either exposes the next comma or recovers the saved statement boundary. -/

section
open Statement (Fragment Rest)
open Expression (Input args rest)
open Entry.Flow.Assignment (name)
open Spec (NumericType Request Variable)

variable {r : Fragment} {i : Fin 26} {kind : NumericType} {tail : Code} {names : List Variable}
  {req : Request}

structure Names (r : Fragment) (xs tail : Code) (names : List Variable) : Prop where
  tokens : Tokens xs
  input : Input r (spaces xs)
  parsed : ∃ n, parse n (spaces xs) = some names
  after : rest xs = tail

theorem Targets.start (h : Targets r last req xs s) : Names r xs req.resume.body req.names := by
  have clean : spaces xs = xs :=
    Entry.Flow.spaces_eq (fun eq => by
      obtain ⟨ys,e⟩ := Control.Path.symbol h.input.toTail.toTokens eq
      exact h.input.trimmed ys e)
  exact ⟨h.input.toTail.toTokens,by rw [clean];exact h.input,
    ⟨(args xs).length,by rw [clean];exact h.names⟩,h.tail⟩

theorem Names.nonempty (h : Names r xs tail names) : names ≠ [] := by
  apply Entry.Flow.Input.Names.nonempty (xs:=unpack xs) (tail:=tail)
  obtain ⟨n,ok⟩ := h.parsed
  exact ⟨⟨n,by rw [h.tokens.source]; exact ok⟩,h.after⟩

theorem Names.letter (h : Names r xs tail names) : Defaults.alpha (head (spaces xs)) := by
  obtain ⟨n,ok⟩ := h.parsed
  apply Classical.byContradiction
  intro no
  rw [invalid h.input no] at ok
  contradiction

inductive Remaining (r : Fragment) (tail : Code) : Code → List Variable → Prop where
  | last {xs : Code} (edge : Rest r xs tail) : Remaining r tail xs []
  | more {xs names : _} (h : Names r xs tail names) : Remaining r tail (.char ',' :: xs) names

theorem Names.restOf (h : Names r xs tail names) (read : Scalar.Parsed r (spaces xs) ys i kind) :
    ∃ rest, names = name i kind :: rest ∧ Remaining r tail ys rest := by
  have after := read.used.next.trans ((Expression.sameRest h.tokens).trans h.after)
  obtain ⟨n,ok⟩ := h.parsed
  cases n with
  | zero => contradiction
  | succ n =>
    by_cases done : Statement.delimiter (head ys)
    · rw [single read done] at ok
      rw [←after]
      exact ⟨[],(Option.some.inj ok).symm,.last (read.tail.finish (read.endOfStatement done) done)⟩
    by_cases comma : head ys = 44
    · obtain ⟨zs,eq⟩ := Control.Path.symbol read.tail.toTokens comma
      change ys = .char ',' :: zs at eq
      subst ys
      rw [another read] at ok
      obtain ⟨rest,p,e⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨input,used,_⟩ := read.punct (by decide)
      exact ⟨rest,e.symm,.more ⟨read.tail.toTokens.tail,input,⟨n,p⟩,
        (Expression.sameRest read.tail.toTokens.tail).symm.trans (used.next.trans after)⟩⟩
    rw [wrongSeparator read done comma] at ok
    contradiction

end

/-! The target list and the answer occupy distinct buffers. They are both above the numeric variable banks, so a scalar write can preserve both cursors. -/

open Expression (PointerAt)
open Entry.Flow renaming address → positionOf

variable {stop : Nat}

structure Buffer (last : Nat) (xs : Code) (s : CPU.State) : Prop where
  fits : last < 65536
  lo : 1024 + size xs ≤ last
  bytes : bytesAt s (positionOf last xs) (packed xs ++ [0])

theorem Buffer.same (h : Buffer last xs s) (mem : t.mem = s.mem) : Buffer last xs t :=
  ⟨h.fits,h.lo,h.bytes.same mem⟩

theorem Buffer.read (h : Buffer last xs s) :
    s.read (.ofNat 64 (positionOf last xs)) = head xs := by
  have data := h.bytes
  unfold head
  cases eq : packed xs <;> rw [eq] at data <;> exact (bytesAt.cons.mp data).1

theorem Buffer.ptr (h : Buffer last xs s) (atX : s.get .X4 = .ofNat 64 (positionOf last xs)) :
    PointerAt last (packed xs) s :=
  ⟨h.fits,Nat.le_trans (Nat.le_add_left _ _) h.lo,h.bytes,atX⟩

theorem Buffer.drop (h : Buffer last (.char ','::xs) s) :
    Buffer last xs s ∧ positionOf last (.char ','::xs) + 1 = positionOf last xs := by
  have lo : 1024 + (size xs + 1) ≤ last := h.lo
  have eq : positionOf last (.char ','::xs)+1 = positionOf last xs := by
    change last - (size xs + 1) + 1 = last - size xs
    omega
  refine ⟨⟨h.fits,by omega,?_⟩,eq⟩
  rw [←eq]
  have data : bytesAt s (positionOf last (.char ','::xs)) (44::(packed xs ++ [0])) := h.bytes
  exact (bytesAt.cons.mp data).2

theorem Normalized.buffer (h : Normalized xs) (cur : Cursor stop (packed xs) s)
    (hi : 63240 ≤ stop) : Buffer stop xs s :=
  ⟨cur.fits,by have := h.bound;omega,cur.data⟩

structure PairAt (last stop : Nat) (xs ys : Code) (s : CPU.State) : Prop where
  program : Buffer last xs s
  target : s.get .X3 = .ofNat 64 (positionOf last xs)
  data : Buffer stop ys s
  field : s.get .X4 = .ofNat 64 (positionOf stop ys)
  high : 63240 ≤ stop
  source : Normalized ys

theorem skip (a : Tokens xs) (cur : PointerAt last (packed xs) s)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.skipSpace
      (s.put .X30 dst.toUInt64.toBitVec))) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t, Path (6 + leading (packed xs)*5) pc s dst t ∧
      Frame s t nextRegs ∧ Cursor last (packed (spaces xs)) t := by
  let a' := s.put .X30 dst.toUInt64.toBitVec
  have fa : Frame s a' [.X30] := Frame.refl.put (by decide)
  have link : CPU.returnPC a' .X30 = dst := by unfold CPU.returnPC a';rw [get_put,ite_eq_left rfl]
  obtain ⟨t,ft,ptr,run⟩ := (cur.keep fa).skip 0
  rw [link] at run
  rw [a.bytes] at ptr
  exact ⟨t,((Path.step bl plain).add (Path.ofZero run)).extend (by omega),
    (fa.weaken (by decide)).trans (ft.weaken (by decide)),ptr⟩

end GWBasic.Proofs.Text.NumericInput
