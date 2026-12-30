import GWBasic.Proofs.Interactive.Input.Submit
import GWBasic.Proofs.Interactive.Tokenizer

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Reader (chars)
open Spec.Tokenizer (trim scanLine)

variable {m t : CPU.State} {gas budget i j : Nat} {xs ys : List UInt8}

theorem noSpaces (q : Mode) (eq : normalized q xs = some ys) : 32 ∉ ys := by
  induction xs generalizing q ys with
  | nil => simp [normalized] at eq; simp [eq]
  | cons b xs ih =>
    rw [normalized] at eq
    by_cases space : b = 32
    · subst b; rw [show action q 32 = .skip by cases q <;> rfl] at eq
      exact ih q eq
    split at eq
    · exact ih _ eq
    · contradiction
    all_goals
      obtain ⟨tail,done,rfl⟩ := Option.map_eq_some_iff.mp eq
      simp [Ne.symm space,ih _ done]

theorem trimmed (no : 32 ∉ xs) : trim (chars xs) = chars xs := by
  have space : ' ' ∉ (chars xs).reverse := by
    rw [List.mem_reverse,chars,List.mem_map]
    rintro ⟨b,h,e⟩
    have same : b = 32 := by rw [← UInt8.toNat_inj,← Reader.char_code b,e]; rfl
    exact no (same ▸ h)
  have cut : ∀ cs : List Char, ' ' ∉ cs → cs.dropWhile (· == ' ') = cs := by
    intro cs ok
    cases cs with
    | nil => rfl
    | cons c cs => rw [List.dropWhile_cons,ite_eq_right (by simp at ok; simp [Ne.symm ok.1])]
  rw [trim,cut _ space,List.reverse_reverse]

/-- The scanner can be started after a prefix already resident in memory.
For an answer that prefix holds the suspended direct command. -/
def region (m : CPU.State) (start count : Nat) : List UInt8 :=
  (List.range count).map fun j => m.read (.ofNat 64 (start+j))

theorem regionAt (m : CPU.State) (start count : Nat) :
    bytesAt m start (region m start count) := by
  intro j hj
  simp [region]

theorem regionLength (m : CPU.State) (start count : Nat) :
    (region m start count).length = count := by simp [region]

attribute [local irreducible] region

def environment (w : Spec.Workspace) (m : CPU.State) : Scan.Environment :=
  ⟨w,m.get .X24,256,region m 256 61184,by rw [regionLength]; decide⟩

abbrev directLine (m : CPU.State) := region m 61440 1800

variable {w : Spec.Workspace} {code : Spec.Code} {target : Bool}

theorem frozen (low : bytesAt t 256 (region m 256 61184))
    (high : bytesAt t 61440 (directLine m)) {i : Nat} {bs : List UInt8}
    (mem : bytesAt m i bs) (start : 256 ≤ i) (limit : i+bs.length ≤ 63240) : bytesAt t i bs := by
  intro j hj
  rw [← mem j hj]
  by_cases small : i+j < 61440
  · have eq := low (i+j-256) (by rw [regionLength]; omega)
    simp only [region,List.getElem_map,List.getElem_range,show 256+(i+j-256) = i+j by omega] at eq
    exact eq
  have eq := high (i+j-61440) (by rw [directLine,regionLength]; omega)
  simp only [directLine,region,List.getElem_map,List.getElem_range,show 61440+(i+j-61440) = i+j by omega] at eq
  exact eq

structure Answer (code : Spec.Code) (m : CPU.State) : Prop where
  src : Source code
  bytes : bytesAt m 63240 (packed code ++ [0])

namespace Extended.Scanner

-- This local path starts at scanPlain, the exit of the preceding filter.
def straight : Text.Block.Region where
  cut _ := false

noncomputable abbrev exec := Text.Block.exec straight

theorem more {gas pc dst s t}
    (h : Text.Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (straight.cut pc || pc == Text.ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Text.Block.more h inside (fun _ impossible => False.elim impossible)

end Extended.Scanner

both_images_in Extended.Scanner

verify_pc L.scanned .. L.scanned_8
verify_pc L.scanPlain .. L.scanPlain_4
verify_pc L.answerReady .. L.answerReady_8

theorem beginScan (row : Row xs m) (ok : LineOK xs) (work : Stored w m)
    (limit : m.get .X11 = .ofNat 64 (1024 + Spec.used w.lines)) (col : m.get .X13 = 0)
    (gas : Nat) :
    ∃ t, exec (gas+2) pc%L.scanPlain m = exec gas pc%L.scan t ∧
      Scan.Tape (environment w m) 65534 0 xs (directLine m) false t := by
  input_pc L.scanPlain .. L.scanPlain_4
  let t := m.put .X12 0
  have fr : Frame m t [.X12] := Frame.refl.put (by decide)
  have base : Scan.Base (environment w m) 65534 m :=
    ⟨work,limit,rfl,col,row.number,regionAt m 256 61184,by decide⟩
  have len : xs.length ≤ 255 := ok.bound
  refine ⟨t,rfl,base.keep fr.mem ?_,ok,by rw [Nat.zero_add]; exact ok.bound,?_,
    row.bytes.same fr.mem,(regionAt m 61440 1800).same fr.mem,?_,?_,?_⟩
  · intro r hr
    apply fr.reg
    simp at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [directLine,regionLength]; omega
  · exact (fr.reg _ (by decide)).trans row.source
  · rw [fr.reg _ (by decide),row.dest,directLine,regionLength]; rfl
  · simp [t,get_put,Scan.mode]

theorem finishScan (work : Stored w m)
    (last : m.get .X11 = .ofNat 64 (1024 + Spec.used w.lines))
    (h : Scan.Tape (environment w m) 65534 i [] (directLine m ++ packed code) target t)
    (gas : Nat) :
    ∃ u, exec (gas+6) pc%L.scanned t = exec gas pc%L.answerReady_12 u ∧
      Intact m u ∧ u.get .X13 = 0 ∧ bytesAt u 63240 (packed code ++ [0]) := by
  let a := 63240 + size code
  have dest : t.get .X3 = .ofNat 64 a := by
    rw [h.dest,List.length_append,directLine,regionLength,← Nat.add_assoc]
  have fit : a < 65536 := by
    have room := h.room
    rw [List.length_append,directLine,regionLength,← Nat.add_assoc] at room
    exact room
  have ge : decide ((63240 : Word) ≤ .ofNat 64 a) = true := by
    rw [decide_eq_true_eq,BitVec.le_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact Nat.le_add_right _ _
  obtain ⟨before,staged⟩ := bytesAt.append.mp h.staged
  rw [directLine,regionLength] at staged
  have low : bytesAt t 256 (Input.region m 256 61184) := h.protectedBytes
  let v := compared (t.put .X0 63240) .X3 63240
  let u := ((v.put .X27 (.ofNat 64 a)).put .X0 0).write (.ofNat 64 a) 0
  have frame : Frame t ((v.put .X27 (.ofNat 64 a)).put .X0 0) [.X0,.X27] := by
    unfold v; keep_registers
  refine ⟨u,?_,⟨?_,?_,?_⟩,(frame.reg _ (by decide)).trans h.column,?_⟩
  · input_pc L.scanned .. L.scanned_8
    rw [BitVec.shiftLeft_zero,ite_eq_left (by simp only [compared_ge,get_put,reduceCtorEq,ite_false,dest]; exact ge)]
    input_pc L.answerReady .. L.answerReady_8
    simp only [get_compared,get_put,reduceCtorEq,ite_true,ite_false,dest,small_mask fit,show CPU.byte 0 = 0 from rfl]
    rfl
  · intro j bs buf left right
    have mem := frozen low before buf left right
    exact (mem.same frame.mem).write (by omega) fit (.inr (by unfold a; omega))
  · exact (frame.reg _ (by decide)).trans (h.stored.current.trans work.current.symm)
  · refine (frame.reg _ (by decide)).trans ?_
    exact h.limit.trans last.symm
  · exact (staged.push fit 0).same rfl

end_images

theorem tokenize (row : Row xs m) (ok : LineOK xs) (no : 32 ∉ xs) (work : Stored w m)
    (limit : m.get .X11 = .ofNat 64 (1024 + Spec.used w.lines)) (col : m.get .X13 = 0)
    (lo : budget+784000 ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.scanPlain m =
      Nat.repeat Scan.warning (scanLine (chars xs)).2 (exec g pc%L.answerReady_12 t) ∧
      Intact m t ∧ t.get .X13 = 0 ∧ Answer (scanLine (chars xs)).1 t := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨a,step,tape⟩ := beginScan row ok work limit col j
  have len : xs.length ≤ 255 := ok.bound
  obtain ⟨i,k,b,mode,ready,left,run⟩ := Scan.loop xs.length (Nat.le_refl _) tape
    (by unfold Scan.allowance; omega : budget+6+4+Scan.allowance xs ≤ j)
  obtain ⟨l,rfl⟩ := splitGas k 6
  have src : Source (scanLine (chars xs)).1 := ⟨xs,ok,rfl⟩
  have eq : scanLine (chars xs) = scanLine.loop [] xs.length false (chars xs) := by
    simp only [scanLine,trimmed no,show (chars xs).length = xs.length by simp [chars]]
  rw [eq] at src ⊢
  obtain ⟨t,finish,keep,zero,answer⟩ := finishScan work limit ready l
  exact ⟨l,t,by omega,by rw [step,run,finish],keep,zero,src,answer⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Input
