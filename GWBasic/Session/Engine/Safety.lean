import GWBasic.Session.Engine.Flow

/-! A static check of all branch targets, including the two return-address
variables. Invalid PCs are faults, never normal interpreter exits. -/

namespace GWBasic.Session.Engine

def addressOK (size : Nat) (p : Int64) : Bool :=
  decide (0 ≤ p.toInt ∧ p.toInt < 8 * (size : Int) ∧ p.toInt % 8 = 0)

def ordinary (r : Var) : Bool := r != .lr && r != .link

def validOp (n i : Nat) : Op → Bool
  | .jump dest => addressOK n dest
  | .ret r => r == .lr || r == .link
  | .call dest => decide (i + 1 < n) && (addressOK n dest || (port? dest).isSome)
  | .branch _ _ _ dest => decide (i + 1 < n) && addressOK n dest
  | .store .. => decide (i + 1 < n)
  | .copy d r => decide (i + 1 < n) && (ordinary d || (d == .link && r == .lr))
  | .set d _ | .add d .. | .sub d .. | .mul d .. | .div d .. | .load d _ =>
    decide (i + 1 < n) && ordinary d

def validGraph (g : Graph) : Bool :=
  decide (2 ≤ g.size ∧ g.size < 65536) &&
    (List.range g.size).all fun i => g[i]?.any (validOp g.size i)

structure Checked where
  code : Graph
  valid : validGraph code

instance : Inhabited Checked := ⟨⟨#[.jump 0, .jump 0], by decide⟩⟩

def returnPC (s : State) (r : Var) := Int64.ofUInt64 (UInt64.ofBitVec (s.get r))

structure Safe (n : Nat) (s : State) : Prop where
  pc : addressOK n s.pc
  lr : addressOK n (returnPC s .lr)
  link : addressOK n (returnPC s .link)

theorem Checked.bounds (g : Checked) : 2 ≤ g.code.size ∧ g.code.size < 65536 := by
  have ok := g.valid
  rw [validGraph, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.1

theorem Checked.fetch (g : Checked) {s : State} (h : Safe g.code.size s) :
    ∃ op, g.code[index s.pc]? = some op ∧ validOp g.code.size (index s.pc) op := by
  have pos := h.pc
  simp only [addressOK, decide_eq_true_eq] at pos
  have ok := g.valid
  rw [validGraph, Bool.and_eq_true, List.all_eq_true] at ok
  have v := ok.2 (index s.pc) (by rw [List.mem_range, index]; omega)
  cases eq : g.code[index s.pc]? with
  | none => rw [eq] at v; contradiction
  | some op => rw [eq] at v; exact ⟨op, rfl, v⟩

variable {n : Nat} {s : State} {p : Int64}

theorem addressOK.next (hp : addressOK n p) (bound : n < 65536)
    (hi : index p + 1 < n) : addressOK n (p + 8) := by
  rw [addressOK, decide_eq_true_eq] at hp ⊢
  unfold index at hi
  rw [Int64.toInt_add]
  change 0 ≤ (p.toInt + 8).bmod (2 ^ 64) ∧
    (p.toInt + 8).bmod (2 ^ 64) < 8 * (n : Int) ∧
    (p.toInt + 8).bmod (2 ^ 64) % 8 = 0
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

theorem addressOK.normal (hp : addressOK n p) : port? p = none := by
  rw [addressOK, decide_eq_true_eq] at hp
  rw [port?, ite_eq_left (show 0 ≤ p from Int64.le_iff_toInt_le.mpr hp.1)]

theorem Safe.atPC (h : Safe n s) (hp : addressOK n p) : Safe n {s with pc := p} :=
  ⟨hp, h.lr, h.link⟩

theorem Safe.put (h : Safe n s) {r : Var} (ok : ordinary r) (v : Word) :
    Safe n (s.put r v) := by
  simp [ordinary] at ok
  refine ⟨h.pc, ?_, ?_⟩
  · simpa [returnPC, State.put, State.get, Std.ExtHashMap.getElem?_insert, ok.1] using h.lr
  · simpa [returnPC, State.put, State.get, Std.ExtHashMap.getElem?_insert, ok.2] using h.link

def resumePort (t : State) : State :=
  match port? t.pc with
  | none => t
  | some _ => eval t (.ret .lr)

theorem Safe.normal (h : Safe n s) : Safe n (resumePort s) := by
  rwa [resumePort, addressOK.normal h.pc]

theorem Safe.eval (h : Safe n s) (bound : n < 65536) (op : Op)
    (ok : validOp n (index s.pc) op) :
    Safe n (resumePort (Engine.eval s op)) := by
  have fall := addressOK.next h.pc bound
  cases op with
  | jump dest => exact (h.atPC ok).normal
  | ret r =>
    simp [validOp] at ok
    rcases ok with rfl | rfl
    · exact (h.atPC h.lr).normal
    · exact (h.atPC h.link).normal
  | call dest =>
    simp only [validOp, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at ok
    have step := fall ok.1
    let t := Engine.eval s (.call dest)
    have lr : addressOK n (returnPC t .lr) := by
      simpa [t, Engine.eval, returnPC, State.put, State.get] using! step
    have link : addressOK n (returnPC t .link) := by
      simpa [t, Engine.eval, returnPC, State.put, State.get,
        Std.ExtHashMap.getElem?_insert] using h.link
    change Safe n (resumePort t)
    unfold resumePort
    have pc : t.pc = dest := rfl
    rw [pc]
    cases eq : port? dest with
    | none =>
      have valid := ok.2.resolve_right (by rw [eq]; decide)
      exact ⟨valid, lr, link⟩
    | some => exact ⟨lr, lr, link⟩
  | branch test a b dest =>
    simp only [validOp, Bool.and_eq_true, decide_eq_true_eq] at ok
    apply Safe.normal
    rw [Engine.eval]
    split
    · exact h.atPC ok.2
    · exact h.atPC (fall ok.1)
  | store =>
    rw [validOp, decide_eq_true_eq] at ok
    exact Safe.normal ⟨fall ok, h.lr, h.link⟩
  | copy d r =>
    simp only [validOp, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      beq_iff_eq] at ok
    have forward := h.atPC (fall ok.1)
    apply Safe.normal
    rcases ok.2 with good | ⟨rfl, rfl⟩
    · exact forward.put good _
    · refine ⟨forward.pc, ?_, ?_⟩ <;>
        simpa [Engine.eval, returnPC, State.put, State.get,
          Std.ExtHashMap.getElem?_insert] using h.lr
  | set | add | sub | mul | div | load =>
    simp only [validOp, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ((h.atPC (fall ok.1)).put ok.2 _).normal

theorem Checked.start (g : Checked) : addressOK g.code.size 0 := by
  have := g.bounds
  simp [addressOK]; omega

theorem Checked.interrupt (g : Checked) : addressOK g.code.size (offset 1) := by
  have := g.bounds
  rw [addressOK, decide_eq_true_eq]
  change 0 ≤ (8 : Int) ∧ 8 < 8 * (g.code.size : Int) ∧ 8 % 8 = 0
  omega

theorem Checked.initial (g : Checked) : Safe g.code.size {} := by
  refine ⟨g.start, ?_, ?_⟩ <;>
    simpa [returnPC, State.get] using! g.start

theorem Safe.submit (g : Checked) (h : Safe g.code.size s) (line : List UInt8) :
    Safe g.code.size (Engine.submit s line) := by
  have go (xs : List (UInt8 × Nat)) (w : State) (hw : Safe g.code.size w) :
      Safe g.code.size (xs.foldl (fun w (b, i) => w.write (.ofNat 64 i) b) w) := by
    induction xs generalizing w with
    | nil => exact hw
    | cons p ps ih => exact ih _ ⟨hw.pc, hw.lr, hw.link⟩
  exact go _ _ (h.atPC g.start)

end GWBasic.Session.Engine
