import GWBasic.Proofs.Interactive.Message

/-! LIST, EDIT and diagnostics share the same printing routines. A
trace describes their action for every incoming keyboard buffer, so
the proof can specialize it to ordinary output or EDIT capture. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.Core GWBasic.AArch64

open Lean Parser.Tactic in
macro "segment_pc " lo:num " .. " hi:num : tactic => do
  let mut rules := #[]
  for addr in [lo.getNat : hi.getNat + 1 : 4] do
    let lemma := mkIdent s!"at{addr}".toName
    rules := rules.push (← `(rwRule| internal ($lemma _)))
  `(tactic| rw [$rules,*])

macro "segment_pc " lo:ident " .. " hi:ident : tactic => do
  `(tactic| segment_pc $(← Site.number lo):num .. $(← Site.number hi):num)

namespace Trace

def put (b : UInt8) (rest : Trace) : Trace := fun cap =>
  if cap.any (fun bs => bs.size ≥ capacity) then rest cap
  else .impure (.writeByte b) fun _ => rest (cap.map (·.push b))

def emit (bs : List UInt8) (rest : Trace) : Trace := bs.foldr put rest

theorem cons (b bs rest) : emit (b :: bs) rest = put b (emit bs rest) := rfl

theorem append (xs ys rest) : emit (xs ++ ys) rest = emit xs (emit ys rest) :=
  List.foldr_append

theorem normal (bs rest) : emit bs rest none = output bs (rest none) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change Freer.impure (.writeByte b) (fun _ => emit bs rest none) = _
    rw [ih]; rfl

theorem capture (bs : List UInt8) (rest : Trace) (buf : Array UInt8) :
    emit bs rest (some buf) =
      let kept := bs.take (capacity - buf.size)
      output kept (rest (some (buf ++ kept.toArray))) := by
  induction bs generalizing buf with
  | nil => simp [emit, output]
  | cons b bs ih =>
    rw [cons, put]
    by_cases full : capacity ≤ buf.size
    · simp [full, ih, Nat.sub_eq_zero_of_le full, output]
    · have eq : capacity - buf.size = capacity - (buf.size + 1) + 1 := by omega
      simp only [Option.any_some, decide_eq_true_eq, ge_iff_le, full, ite_false, Option.map_some,
        eq, List.take_succ_cons, output, List.foldr_cons]
      rw [ih]
      simp [-Array.append_singleton, Array.push_eq_append, output]

theorem start (bs : List UInt8) (rest : Trace) :
    emit bs rest (some #[]) = output (bs.take capacity) (rest (some (bs.take capacity).toArray)) := by
  rw [capture]
  simp

end Trace

theorem segment_put (s : CPU.State) (gas : Nat) :
    segment (gas + 1) pc%L.device_put s =
      Trace.put (CPU.byte (s.get .X0)) (segment gas (CPU.returnPC s .X30) s) := by
  have act : atInstruction pc%L.device_put s =
      .ok (.write (CPU.byte (s.get .X0)), located (CPU.returnPC s .X30) s) := by
    rw [fetch pc%L.device_put (by decide)]
    rfl
  unfold atInstruction at act
  funext cap
  rw [segment, advance]
  unfold located at *
  rw [act]
  rfl

theorem Message.segment {pc dst bs} (msg : Message pc dst bs) (s : CPU.State) (gas : Nat) :
    ∃ t, Frame s t [.X0, .X30] ∧
      segment (gas + 3 * bs.length) pc s = Trace.emit bs (segment gas dst t) := by
  induction msg generalizing s with
  | done => exact ⟨_, Frame.refl, rfl⟩
  | @byte pc dst b bs load bl _ ih =>
    let t := (s.put .X0 (CPU.widen b)).put .X30 (pc + 8).toUInt64.toBitVec
    have ht : Frame s t [.X0, .X30] := (Frame.refl.put (by decide)).put (by decide)
    have addr : CPU.returnPC t .X30 = pc + 8 := by
      rw [CPU.returnPC, show t.get .X30 = (pc + 8).toUInt64.toBitVec by
        unfold t; rw [get_put, ite_eq_left rfl]]
    have char : CPU.byte (t.get .X0) = b := by simp [t, get_put, CPU.byte, CPU.widen]
    obtain ⟨u, hu, tail⟩ := ih t
    refine ⟨u, ht.trans hu, ?_⟩
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc, internal (load _), internal (bl _),
      segment_put, char, addr, tail, Trace.cons]

def encoded (s : String) := s.toUTF8.data.toList

theorem encoded_append (s t : String) : encoded (s ++ t) = encoded s ++ encoded t := by
  simp only [encoded, String.toUTF8_eq_toByteArray, String.toByteArray_append,
    ByteArray.data_append, Array.toList_append]

end GWBasic.Proofs.Interactive.Entry
