import GWBasic.Proofs.Interactive.Input.Filter

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64

variable {m t : CPU.State} {gas budget i : Nat} {xs ys out : List UInt8} {q : Mode}

/-- The normalized source is entirely in page zero. The packed answer
will start immediately after the region reserved for a direct command. -/
structure Row (xs : List UInt8) (m : CPU.State) : Prop where
  bytes : bytesAt m 0 (xs ++ [0])
  source : m.get .X2 = 0
  dest : m.get .X3 = 63240
  number : m.get .X7 = 65534

both_images

private theorem closeRow (h : Filtering q i [] out m) (fr : Frame m t fetchRegs)
    (byte : t.get .X1 = CPU.widen 0) (gas : Nat) :
    ∃ u, exec (gas+6) pc%L.answerEnd t = exec gas pc%L.scanPlain u ∧ Keeps m u ∧ Row out u := by
  have fit : out.length < 256 := by have := h.compact; have := h.length; omega
  have dest := (fr.reg .X3 (by decide)).trans h.dest
  input_pc L.answerEnd .. L.answerEnd_20
  simp only [get_put,ite_true,reduceCtorEq,ite_false,dest,small_mask (by omega : out.length < 65536),
    byte,byte_widen]
  let a := t.put .X27 (.ofNat 64 out.length)
  have fa : Frame t a [.X27] := Frame.refl.put (by decide)
  let b := a.write (.ofNat 64 out.length) 0
  let c := ((b.put .X2 0).put .X3 63240).put .X7 65534
  have fc : Frame b c [.X2,.X3,.X7] := by unfold c; keep_registers
  have keep := ((Keeps.frame fr).trans (Keeps.frame fa)).trans (Keeps.write a fit 0)
  have mem := (h.staged.same (fa.mem.trans fr.mem)).push (by omega) 0
  rw [Nat.zero_add] at mem
  refine ⟨c,rfl,keep.trans (Keeps.frame fc),mem.same fc.mem,?_,?_,?_⟩ <;> simp [c,get_put]

def Filtered (budget : Nat) (m : CPU.State) (out : List UInt8)
    (result : Option (List UInt8)) (run : Outcome) : Prop :=
  ∃ g t, budget ≤ g ∧ Keeps m t ∧
    match result with
    | none => run = exec g pc%L.redoInput t
    | some ys => run = exec g pc%L.scanPlain t ∧ Row (out ++ ys) t

private theorem recurse (q : Mode) (b : UInt8) (xs out : List UInt8) (keep : Keeps m t)
    (ok : action q b ≠ .reject) {run : Outcome}
    (result : Filtered budget t (extend out b (action q b)) (normalized (nextMode q (action q b)) xs) run) :
    Filtered budget m out (normalized q (b::xs)) run := by
  obtain ⟨g,u,left,ku,step⟩ := result
  refine ⟨g,u,left,keep.trans ku,?_⟩
  rw [normalized]
  generalize action q b = act at *
  cases act with
  | reject => contradiction
  | skip => exact step
  | comma | suffix | point | copy =>
    simp only [extend,reduceCtorEq,ite_false,nextMode] at step
    split at step <;> rename_i eq <;> simp [eq,List.append_assoc] at step ⊢ <;> exact step

theorem filter (h : Filtering q i xs out m) (ok : LineOK xs)
    (lo : budget+27+27*xs.length ≤ gas) :
    Filtered budget m out (normalized q xs) (exec gas pc%L.answerChar m) := by
  induction xs generalizing i out m gas q with
  | nil =>
    obtain ⟨k,rfl⟩ := splitGas gas 21
    obtain ⟨g,t,left,run,fr,byte,_⟩ := fetchChar h k
    rw [run,ite_eq_left (by rfl)]
    obtain ⟨j,rfl⟩ := splitGas g 6
    obtain ⟨u,last,keep,row⟩ := closeRow h fr byte j
    rw [normalized]
    exact ⟨j,u,by omega,keep,last,by simpa using row⟩
  | cons b xs ih =>
    have pr := ok.printable b (by simp)
    have nz : b ≠ 0 := by intro eq; subst b; exact (by decide : ¬32 ≤ (0 : UInt8).toNat) pr.1
    rw [List.length_cons] at lo
    obtain ⟨k,rfl⟩ := splitGas gas 21
    obtain ⟨g,t,left,run,fr,byte,ptr⟩ := fetchChar h k
    rw [run,ite_eq_right (show (b::xs).headD 0 ≠ 0 from nz)]
    simp only [List.headD_cons] at byte ⊢
    by_cases bad : action q b = .reject
    · rw [bad,actionPC,normalized,bad]
      exact ⟨g,t,by omega,Keeps.frame fr,rfl⟩
    obtain ⟨j,rfl⟩ := splitGas g 6
    obtain ⟨l,u,spare,step,keep,next⟩ := advance h fr byte ptr bad j
    rw [step]
    have tail : LineOK xs :=
      ⟨Nat.le_trans (Nat.le_succ _) ok.bound,fun c hc => ok.printable c (List.mem_cons_of_mem _ hc)⟩
    exact recurse q b xs out keep bad (ih next tail (gas := l) (by omega))

end_images

theorem normalized_sublist (q : Mode) (eq : normalized q xs = some ys) : List.Sublist ys xs := by
  induction xs generalizing q ys with
  | nil => simp [normalized] at eq; simp [eq]
  | cons b xs ih =>
    rw [normalized] at eq
    split at eq
    · exact (ih _ eq).cons _
    · contradiction
    all_goals
      obtain ⟨tail,done,rfl⟩ := Option.map_eq_some_iff.mp eq
      exact (ih _ done).cons_cons _

theorem normalLine (ok : LineOK xs) (eq : normalized .start xs = some ys) : LineOK ys :=
  let sub := normalized_sublist _ eq
  ⟨Nat.le_trans sub.length_le ok.bound,fun c hc => ok.printable c (sub.subset hc)⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Input
