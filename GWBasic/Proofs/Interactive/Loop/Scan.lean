import GWBasic.Proofs.Interactive.Expression.Next
import GWBasic.Proofs.Interactive.Loop.Classify

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop.Search

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token spaces scanNext)
open Lexical (stepMode)

variable {m t : CPU.State} {gas stop n budget : Nat} {xs : Code} {x : Token} {inList : Bool}
  {rs : List XReg}

/-- A live comma list can only be in ordinary code. Quoted and comment
tokens retain their spelling, so this condition matters for name lookup. -/
structure Region (inList : Bool) (xs : Code) : Prop where
  shape : ∃ q, Shape q xs ∧ (inList = true → q = .code)
  size : weight xs ≤ capacity

theorem Region.start (h : Reach xs) : Region false xs := ⟨⟨_,h.shape,by simp⟩,h.bound⟩

theorem Region.step (h : Region inList (x::xs)) :
    Region (inList && !stopList x) xs := by
  obtain ⟨q,ok,code⟩ := h.shape
  refine ⟨⟨_,ok.step,?_⟩,Nat.le_trans (weight_le (List.suffix_cons _ _)) h.size⟩
  intro valid
  rw [Bool.and_eq_true] at valid
  rw [code valid.1]
  have no := valid.2
  simp [stopList] at no
  simp [stepMode,no.1.1.1.2,no.1.1.2,no.1.2,no.2]

theorem Region.after (h : Region inList (x::xs))
    (ok : x = .keyword .forLoop ∨ x = .keyword .nextLoop ∨ inList = true ∧ x = .char ',') :
    Reach xs ∧ (tokenBytes x).length = 1 := by
  obtain ⟨q,shape,code⟩ := h.shape
  have bound := Nat.le_trans (weight_le (List.suffix_cons x xs)) h.size
  rcases ok with rfl | rfl | ⟨yes,rfl⟩
  · have eq : q = .code := shape.head.1
    subst q
    exact ⟨⟨shape.step,bound⟩,rfl⟩
  · have eq : q = .code := shape.head.1
    subst q
    exact ⟨⟨shape.step,bound⟩,rfl⟩
  have eq := code yes
  subst q
  exact ⟨⟨shape.step,bound⟩,rfl⟩

abbrev regs : List XReg := [.X5,.X6,.X30,.X4,.X27,.X1]

def rowPC : Sum Nat Code → Int64
  | .inl _ => pc%L.scanLoopLine
  | .inr _ => pc%L.matchingNext_4

def Result (stop bound : Nat) (m : CPU.State) : Sum Nat Code → Prop
  | .inl n => Cursor stop [] m ∧ m.get .X6 = .ofNat 64 n ∧ n ≤ bound
  | .inr ys => Cursor stop ys m ∧ Reach ys

def Ran (stop bound budget : Nat) (m : CPU.State) (run : Cycle Model.State) (r : Sum Nat Code) :=
  ∃ g t, budget ≤ g ∧ run = exec g (rowPC r) t ∧ Frame m t regs ∧ Result stop bound t r

theorem Ran.before {run : Cycle Model.State} {r : Sum Nat Code} {bound : Nat}
    (h : Ran stop bound budget t run r) (fr : Frame m t rs)
    (sub : rs ⊆ regs := by decide) : Ran stop bound budget m run r := by
  obtain ⟨g,u,low,step,fu,done⟩ := h
  exact ⟨g,u,low,step,(fr.weaken sub).trans fu,done⟩

private theorem matching (cur : Cursor stop (x::xs) m) (src : Reach xs)
    (one : (tokenBytes x).length = 1) (zero : m.get .X6 = .ofNat 64 0)
    (lo : budget+9+5*size xs ≤ gas) (bound : Nat) :
    Ran stop bound budget m (exec gas pc%L.foundNext m) (.inr (spaces xs)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 3
  execute_pc L.foundNext .. L.foundNext_4
  rw [ite_eq_left (by simp [compared_eq,zero]),more (step%L.matchingNext _)]
  have fr : Frame m (compared m .X6 0) [] := Frame.refl.cmp
  have used : leading (packed xs) ≤ size xs := leading_le _
  obtain ⟨l,rfl⟩ : ∃ l, k = l+5+leading (packed xs)*5+1 :=
    ⟨k-(6+leading (packed xs)*5),by omega⟩
  obtain ⟨t,run,ft,next⟩ := Expression.nextCall (cur.keep fr).toBuffer (cur.keep fr).ptr
    one pc%L.matchingNext_4 l
  exact ⟨l,t,by omega,run,(fr.weaken (by decide)).trans (ft.weaken (by decide)),next,src.spaces⟩

private theorem nested (count : m.get .X6 = .ofNat 64 (n+1)) (fit : n+1 ≤ 65536) (gas : Nat) :
    ∃ t, exec (gas+5) pc%L.foundNext m = exec gas pc%L.scanLoop t ∧
      Frame m t [.X5,.X6] ∧ t.get .X5 = flag true ∧ t.get .X6 = .ofNat 64 n := by
  have nz : m.get .X6 ≠ 0 := by
    rw [count,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change n+1 ≠ 0
    omega
  execute_pc L.foundNext .. L.foundNext_4
  rw [ite_eq_right (by simp [compared_eq]; exact nz)]
  execute_pc L.foundNext_8 .. L.foundNext_16
  refine ⟨_,rfl,?_,by simp [get_put,flag],?_⟩
  · keep_registers
  simp [get_put,get_compared,count,BitVec.ofNat_add,BitVec.add_sub_cancel]

private theorem ignored (count : m.get .X6 = .ofNat 64 n) (state : m.get .X5 = flag inList)
    (x : Token) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+2) (if inList && stopList x then pc%L.resetList else pc%L.scanLoop) m =
      exec g pc%L.scanLoop t ∧ Frame m t [.X5] ∧ t.get .X5 = flag (inList && !stopList x) ∧
      t.get .X6 = .ofNat 64 n := by
  by_cases reset : (inList && stopList x) = true
  · rw [ite_eq_left reset]
    execute_pc L.resetList .. L.resetList_4
    exact ⟨gas,_,Nat.le_refl _,rfl,Frame.refl.put (by decide),
      by simp [get_put,flag,(Bool.and_eq_true _ _).mp reset |>.2],by simp [get_put,count]⟩
  rw [ite_eq_right reset]
  have same : (inList && !stopList x) = inList := by cases inList <;> simp_all
  rw [same]
  exact ⟨gas+2,m,by omega,rfl,Frame.refl,state,count⟩

theorem cons (n : Nat) (inList : Bool) (x : Token) (xs : Code) :
    scanNext.loop n inList (x::xs) =
      if x == .keyword .forLoop then scanNext.loop (n+1) false xs
      else if x == .keyword .nextLoop || (inList && x == .char ',') then
        match n with
        | 0 => .inr (spaces xs)
        | k+1 => scanNext.loop k true xs
      else scanNext.loop n (inList && !stopList x) xs := by
  cases n <;> rw [scanNext.loop] <;> rfl

/-- The scan charges for packed bytes. A quoted character and a
multi-byte numeric constant each advance the cursor by one token. -/
theorem scan {bound : Nat} (cur : Cursor stop xs m) (src : Region inList xs)
    (count : m.get .X6 = .ofNat 64 n) (state : m.get .X5 = flag inList)
    (depth : n + size xs ≤ bound) (fit : bound ≤ 65536) (lo : budget+2+40*size xs ≤ gas) :
    Ran stop bound budget m (exec gas pc%L.findNext m) (scanNext.loop n inList xs) := by
  induction xs generalizing m gas n inList with
  | nil =>
    obtain ⟨k,rfl⟩ := splitGas gas 2
    rw [scanNext.loop]
    execute_pc L.findNext .. L.findNext_4
    have zero : (compared m .X1 0).equal = true := beq_iff_eq.mpr cur.val
    rw [ite_eq_left zero]
    have fr : Frame m (compared m .X1 0) [] := Frame.refl.cmp
    exact ⟨k,_,by omega,rfl,fr.weaken (by decide),cur.keep fr,count,by omega⟩
  | cons x xs ih =>
    have sz := (Store.tag_ok cur.ok).2.1
    rw [size_cons] at depth lo
    obtain ⟨g,t,left,run,ft⟩ := classify cur state (by omega : budget+2+40*size xs+17+21 ≤ gas)
    have ct := cur.keep ft
    have cnt := (ft.reg _ (by decide)).trans count
    have list := (ft.reg _ (by decide)).trans state
    have follow : ∀ {q a d b}, Cursor stop (x::xs) a → Region b xs →
        a.get .X6 = .ofNat 64 d → a.get .X5 = flag b → d ≤ n+1 →
        budget+2+40*size xs+12 ≤ q →
        Ran stop bound budget a (exec q pc%L.scanLoop a) (scanNext.loop d b xs) := by
      intro q a d b ca region newDepth newFlag boundDepth enough
      obtain ⟨j,rfl⟩ := splitGas q 1
      obtain ⟨i,rfl⟩ := splitGas j 11
      obtain ⟨k,u,low,step,fu,cu⟩ := skipToken ca pc%L.findNext i
      change exec _ _ (a.put .X30 pc%L.findNext) = _ at step
      rw [more (step%L.scanLoop _),step]
      exact (ih cu region ((fu.reg _ (by decide)).trans newDepth)
        ((fu.reg _ (by decide)).trans newFlag) (by omega) (by omega)).before fu
    rw [run,choice,cons]
    apply Ran.before _ ft
    split
    · rename_i forToken
      have shape := (src.after (.inl (beq_iff_eq.mp forToken))).1
      obtain ⟨k,rfl⟩ := splitGas g 3
      execute_pc L.nestedFor .. L.resetList_4
      let a := (t.put .X6 (t.get .X6 + 1)).put .X5 0
      have fa : Frame t a [.X5,.X6] := by unfold a; keep_registers
      exact (follow (ct.keep fa) (Region.start shape)
        (by simp [a,get_put,cnt,BitVec.ofNat_add] : a.get .X6 = .ofNat 64 (n+1))
        (by simp [a,get_put,flag]) (by omega) (by omega : budget+2+40*size xs+12 ≤ k)).before fa
    split
    · rename_i nextToken
      simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at nextToken
      obtain ⟨shape,one⟩ := src.after (.inr nextToken)
      cases n with
      | zero => exact matching ct shape one cnt (by omega) bound
      | succ n =>
        obtain ⟨k,rfl⟩ := splitGas g 5
        obtain ⟨a,step,fa,flag',depth'⟩ := nested cnt (by omega) k
        rw [step]
        have inside : Region true xs := ⟨⟨_,shape.shape,fun _ => rfl⟩,shape.bound⟩
        exact (follow (ct.keep fa) inside depth' flag' (by omega) (by omega)).before fa
    · obtain ⟨l,rfl⟩ := splitGas g 2
      obtain ⟨k,a,low,step,fa,flag',depth'⟩ := ignored cnt list x l
      rw [step]
      exact (follow (ct.keep fa) src.step depth' flag' (by omega) (by omega)).before fa

end GWBasic.Proofs.Interactive.Entry.Flow.Loop.Search
