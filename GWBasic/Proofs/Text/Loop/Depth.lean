import GWBasic.Proofs.Text.Loop.ScanWords

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Tokens)
open Entry (Frame get_put get_compared compared compared_eq)
open Entry.Flow (packed head space_free)
open Statement (Cursor Fragment)
open Expression (Input Path extendStep)
open Control.Path (exec more)
open Spec (Code Token spaces findNext)
open Kraken.AArch64 (MachineState)
open Control.Stack (Loose alignedShape)
open Screen (Aligned)
open Entry.Flow.Loop.Search (stopList flag)
open Entry.Store.Extended (tag_ok)

variable {u : MachineState} {s t : CPU.State} {stop n : Nat} {r : Fragment} {xs : Code} {b : UInt8}
  {x : Token} {list : Bool} {depth : Nat}

/-! A NEXT token or a comma in an active NEXT list always puts the following counter at a lexer boundary. -/

def InList (list : Bool) (xs : Code) := list = true → Loose xs

theorem skipList {next : Bool} (state : InList list (x::xs)) (eq : visit x list = .skip next) :
    InList next xs := by
  intro active
  rw [visit] at eq
  split at eq
  · contradiction
  split at eq
  · contradiction
  have yes := (Visit.skip.inj eq).trans active
  obtain ⟨prior,no⟩ := Bool.and_eq_true_iff.mp yes
  apply (state prior).tail
  simp [stopList] at no
  exact ⟨no.1.1.1.1,no.1.1.2,no.1.1.1.2,no.1.2,no.2⟩

theorem closeList (suf : List.IsSuffix (x::xs) r.encoded.body)
    (state : InList list (x::xs)) (eq : visit x list = .close) :
    Aligned xs ∧ (tokenBytes x).length = 1 := by
  rw [visit] at eq
  split at eq
  · contradiction
  split at eq
  · rename_i yes
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at yes
    rcases yes with rfl | ⟨on,rfl⟩
    · exact ⟨Conditional.alignedAfter suf,rfl⟩
    exact ⟨(state on).comma.punct (by decide),rfl⟩
  contradiction

theorem afterClose (suf : List.IsSuffix (x::xs) r.encoded.body) (a : Tokens (x::xs))
    (align : Aligned xs) : Input r (spaces xs) := by
  have tail : Control.Tail r xs := ⟨a.tail,(List.suffix_cons _ _).trans suf,alignedShape align⟩
  exact ⟨tail.spaced,align.spaces,space_free _⟩

/-! Decode the test chains in findNext. Markers for extended text keywords cannot be confused with FOR, NEXT, REM or DATA. -/

section
open Entry.Test (Case Checks)
open Entry.Scan (byte_eq)

verify_text L.scanLoop .. L.resetList_4
verify_text L.foundNext .. L.foundNext_16
verify_text L.matchingNext .. L.matchingNext

def firstTests : List Case :=
  [⟨.eq,0,textpc%L.scanLoopLine⟩,⟨.eq,130,textpc%L.nestedFor⟩,⟨.eq,131,textpc%L.foundNext⟩]

def listTests : List Case :=
  [⟨.eq,58,textpc%L.resetList⟩,⟨.eq,34,textpc%L.resetList⟩,⟨.eq,39,textpc%L.resetList⟩,
   ⟨.eq,143,textpc%L.resetList⟩,⟨.eq,132,textpc%L.resetList⟩,⟨.eq,44,textpc%L.foundNext⟩]

theorem firstChain : Checks exec .X1 textpc%L.findNext_24 textpc%L.findNext firstTests := by
  text_chain L.findNext to L.findNext_24

theorem listChain : Checks exec .X1 textpc%L.findNext_80 textpc%L.findNext_32 listTests := by
  text_chain L.findNext_32 to L.findNext_80

theorem firstSelect (a : Tokens (x::xs)) :
    Entry.Test.select textpc%L.findNext_24 (CPU.widen (head (x::xs))) firstTests =
      if x == .keyword .forLoop then textpc%L.nestedFor
      else if x == .keyword .nextLoop then textpc%L.foundNext else textpc%L.findNext_24 := by
  have nz : CPU.widen (head (x::xs)) ≠ 0 := mt (byte_eq (v:=0)).mp
    (by rw [Entry.Flow.head_cons];exact (tag_ok a.ok).1)
  have f : CPU.widen (head (x::xs)) = 130 ↔ x = .keyword .forLoop := by
    rw [Entry.Flow.head_cons];exact (byte_eq (v:=keywordByte .forLoop)).trans (Conditional.tagKeyword a)
  have e : CPU.widen (head (x::xs)) = 131 ↔ x = .keyword .nextLoop := by
    rw [Entry.Flow.head_cons];exact (byte_eq (v:=keywordByte .nextLoop)).trans (Conditional.tagKeyword a)
  simp only [firstTests,Entry.Test.select,Case.holds,beq_iff_eq,nz,f,e,ite_false]

theorem listSelect (a : Tokens (x::xs)) :
    Entry.Test.select textpc%L.findNext_80 (CPU.widen (head (x::xs))) listTests =
      if x == .char ',' then textpc%L.foundNext
      else if stopList x then textpc%L.resetList else textpc%L.findNext_80 := by
  have eq (b : UInt8) (l : 32 ≤ b.toNat) (u : b.toNat ≤ 126) :
      CPU.widen (head (x::xs)) = CPU.widen b ↔ x = .char (Char.ofNat b.toNat) := by
    rw [byte_eq]
    constructor
    · intro h
      obtain ⟨_,eq⟩ := Control.Path.symbol a h l u
      exact (List.cons.inj eq).1
    rintro rfl
    rw [Entry.Flow.head_cons]
    change (Char.ofNat b.toNat).toNat.toUInt8 = b
    rw [Entry.Reader.char_code];simp
  have col : CPU.widen (head (x::xs)) = 58 ↔ x = .char ':' := eq 58 (by decide) (by decide)
  have qt : CPU.widen (head (x::xs)) = 34 ↔ x = .char '"' := eq 34 (by decide) (by decide)
  have apo : CPU.widen (head (x::xs)) = 39 ↔ x = .char '\'' := eq 39 (by decide) (by decide)
  have rem : CPU.widen (head (x::xs)) = 143 ↔ x = .keyword .rem := by
    rw [Entry.Flow.head_cons];exact (byte_eq (v:=keywordByte .rem)).trans (Conditional.tagKeyword a)
  have dat : CPU.widen (head (x::xs)) = 132 ↔ x = .keyword .data := by
    rw [Entry.Flow.head_cons];exact (byte_eq (v:=keywordByte .data)).trans (Conditional.tagKeyword a)
  have comma : CPU.widen (head (x::xs)) = 44 ↔ x = .char ',' := eq 44 (by decide) (by decide)
  simp only [listTests,Entry.Test.select,Case.holds,beq_iff_eq,col,qt,apo,rem,dat,comma,stopList,Bool.or_eq_true]
  by_cases yes : x = .char ','
  · subst x;decide
  simp only [yes,ite_false]
  grind

end

/-! FOR and NEXT are recognized at every depth. Only a live NEXT list requires testing for punctuation. -/

def visitPC (list : Bool) : Visit → Int64
  | .nest => textpc%L.nestedFor
  | .close => textpc%L.foundNext
  | .skip next => if list && !next then textpc%L.resetList else textpc%L.scanLoop

theorem classify (a : Tokens (x::xs)) (cur : Cursor stop (packed (x::xs)) s)
    (state : s.get .X5 = flag list) :
    ∃ t, Frame s t [] ∧ Path 21 textpc%L.findNext s (visitPC list (visit x list)) t := by
  obtain ⟨u,fu,first⟩ := Path.test firstChain s
  rw [show s.get .X1 = CPU.widen (head (x::xs)) from cur.head,firstSelect a] at first
  rw [visit]
  by_cases nested : x = .keyword .forLoop
  · simp only [beq_iff_eq,nested,ite_true] at first ⊢
    exact ⟨u,fu,first.extend (by decide)⟩
  by_cases next : x = .keyword .nextLoop
  · simp only [beq_iff_eq,next,ite_true,Bool.or_eq_true,true_or] at first ⊢
    exact ⟨u,fu,first.extend (by decide)⟩
  simp only [beq_iff_eq,nested,next,ite_false,Bool.or_eq_true,false_or] at first ⊢
  let b := compared u .X5 0
  have fb : Frame s b [] := fu.cmp
  have second := steps% L.findNext_24 .. L.findNext_28 from u
  cases list with
  | false =>
    rw [ite_eq_left (by simp [compared_eq,fu.reg .X5 (by decide),state,flag])] at second
    simp only [Bool.false_and,Bool.false_eq_true,ite_false]
    exact ⟨b,fb,(first.add second).extend (by decide)⟩
  | true =>
    rw [ite_eq_right (by simp [compared_eq,fu.reg .X5 (by decide),state,flag])] at second
    obtain ⟨t,ft,third⟩ := Path.test listChain b
    rw [fb.reg .X1 (by decide),show s.get .X1 = CPU.widen (head (x::xs)) from cur.head,
      listSelect a] at third
    have path := (first.add second).add third
    have fr := fb.trans ft
    simp only [Bool.true_and,beq_iff_eq] at path ⊢
    by_cases comma : x = .char ','
    · rw [ite_eq_left comma] at path ⊢
      exact ⟨t,fr,path.extend (by decide)⟩
    rw [ite_eq_right comma] at path ⊢
    cases cond : stopList x <;> rw [cond] at path
    · rw [ite_eq_right (by decide)] at path
      exact ⟨t,fr,extendStep path (textstep%L.findNext_80 _)⟩
    rw [ite_eq_left rfl] at path
    exact ⟨t,fr,path.extend (by decide)⟩

/-! X6 counts unmatched nested FORs. X5 records whether a comma would close another loop. -/

inductive Decision
  | hit
  | follow (depth : Nat) (list : Bool)

def choose (depth : Nat) : Visit → Decision
  | .nest => .follow (depth+1) false
  | .skip l => .follow depth l
  | .close => match depth with
    | 0 => .hit
    | n+1 => .follow n true

def Decision.target : Decision → Int64
  | .hit => textpc%L.matchingNext
  | .follow .. => textpc%L.scanLoop

def Decision.regs (s : CPU.State) : Decision → Prop
  | .hit => True
  | .follow n l => s.get .X6 = .ofNat 64 n ∧ s.get .X5 = flag l

theorem decideStep (val : s.get .X6 = .ofNat 64 depth) (small : depth ≤ 65536)
    (state : s.get .X5 = flag list) (x : Token) :
    ∃ t, Path 5 (visitPC list (visit x list)) s (choose depth (visit x list)).target t ∧
      Frame s t [.X5,.X6] ∧ (choose depth (visit x list)).regs t := by
  rw [visit]
  split
  · have step := steps% L.nestedFor .. L.resetList_4 from s
    refine ⟨_,step.extend (by decide),?_,?_,?_⟩
    · keep_registers
    · simp [get_put,val,BitVec.ofNat_add]
    simp [get_put,flag]
  split
  · have step := steps% L.foundNext .. L.foundNext_4 from s
    cases depth with
    | zero =>
      rw [ite_eq_left (by simp [compared_eq,val])] at step
      exact ⟨_,step.extend (by decide),Frame.refl.cmp,trivial⟩
    | succ n =>
      have nz : s.get .X6 ≠ 0 := by
        rw [val,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        change n+1 ≠ 0
        omega
      rw [ite_eq_right (by simp [compared_eq];exact nz)] at step
      have all := step.add (steps% L.foundNext_8 .. L.foundNext_16 from (compared s .X6 0))
      refine ⟨_,all,?_,?_,?_⟩
      · keep_registers
      · simp [get_put,get_compared,val,BitVec.ofNat_add,BitVec.add_sub_cancel]
      simp [get_put,flag]
  cases list with
  | false => exact ⟨s,.refl,.refl,val,state⟩
  | true =>
    cases stopList x with
    | false => exact ⟨s,.refl,.refl,val,state⟩
    | true =>
      have step := steps% L.resetList .. L.resetList_4 from s
      exact ⟨_,step.extend (by decide),Frame.refl.put (by decide),by simp [get_put,val],by simp [get_put,flag]⟩

end GWBasic.Proofs.Text.Loop
