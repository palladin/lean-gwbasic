import GWBasic.Proofs.Text.Answer.Wait

/-! Between suspension and return, the answer occupies bytes 0 through 255. Clearing the answer flag restores every other low-memory byte, including saved cursors and loop frames. -/

namespace GWBasic.Proofs.Text.Answer

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
open Interactive.Entry (Writes get_write read_put)
open Expression.Temps (At)
variable {line : List UInt8} {flag : UInt8} {v : CPU.State} {y : MachineState}
open ImageIndex (code poll linked)
open Expression.Symbols


structure Resumed (s : CPU.State) (m : MachineState) (line : List UInt8)
    (pc : Int64) (t : CPU.State) (u : MachineState) : Prop where
  here : Reader.Result s m pc t u
  low : ∀ i, 256 ≤ i → i < 65536 → t.read (.ofNat 64 i) = s.read (.ofNat 64 i)
  regs : ∀ r ∉ [XReg.X0,.X27,.X30], t.get r = s.get r
  bytes : bytesAt t 0 (line++[0])

theorem Resumed.keeps (h : Resumed s m line dst t u) (buf : bytesAt s i bs)
    (lo : 256 ≤ i) (hi : i+bs.length ≤ 65536) : bytesAt t i bs := by
  intro j lt
  rw [h.low _ (by omega) (by omega)]
  exact buf _ lt

theorem Resumed.live (h : Resumed s m line dst t u) (old : Live w env shadow pc s m) :
    Live w env shadow dst t u := by
  have work := old.stored
  refine ⟨old.saved.unchanged h.here.memory,?_,(h.regs _ (by decide)).trans old.limit,
    ⟨h.here.rep,h.here.base,h.here.stack,h.here.slot,⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩⟩
  refine ⟨work.capacity,(h.regs _ (by decide)).trans work.current,by rw [h.regs _ (by decide)];exact work.limit,
    h.keeps work.listing (by decide) ?_,h.keeps work.idle (by decide) (by decide),work.typed,?_⟩
  · rw [program_size];have := work.capacity;omega
  intro i kind
  apply h.keeps (work.values i kind)
  · cases kind <;> simp [Interactive.slot] <;> omega
  have typed := work.typed i kind
  cases eq : Interactive.scalar shadow i kind <;> rw [eq] at typed <;> cases typed <;>
    simp [Interactive.slot,valueBytes,littleEndian,Spec.Value.kind] <;> omega

theorem Resumed.frames {fs} (h : Resumed s m line dst t u) (stack : Frames.Represents w shadow fs s) :
    Frames.Represents w shadow fs t :=
  stack.preserve fun buf window => h.keeps buf (by omega) (by omega)

theorem low (flagged : v.mem = (s.write 876 flag).mem) (idle : bytesAt s 876 [0])
    (ok : LineOK line) (mem : t.mem = ((CPU.submit v line).write 876 0).mem)
    (i : Nat) (lo : 256 ≤ i) (hi : i < 65536) :
    t.read (.ofNat 64 i) = s.read (.ofNat 64 i) := by
  have same : t.read (.ofNat 64 i) = ((CPU.submit v line).write 876 0).read (.ofNat 64 i) := by
    rw [CPU.State.read,mem];rfl
  rw [same]
  by_cases eq : i = 876
  · subst i;rw [(bytesAt.cons.mp idle).1];simp [CPU.State.read,CPU.State.write]
  rw [show (876 : Word) = 876#64 by rfl,write_other _ (a:=876) (by decide) hi (Ne.symm eq),
    submit_preserves _ ok _ lo hi]
  have atFlag : v.read (.ofNat 64 i) = (s.write 876 flag).read (.ofNat 64 i) := by
    rw [CPU.State.read,flagged];rfl
  rw [atFlag,show (876 : Word) = 876#64 by rfl,write_other _ (a:=876) (by decide) hi (Ne.symm eq)]

theorem restored (h : Live w env shadow pc s m)
    (flagged : Frame (s.write 876 flag) v [.X30]) (prior : CPU.PreservesUpper m.data y.data)
    (ok : LineOK line) {a : MachineState} (sent : Transferred y line a)
    (fr : Frame ((CPU.submit v line).write 876 0) t [.X0,.X27])
    (rep : Block.Represents (located dst t) u)
    (high : CPU.PreservesUpper (checked a.data flag) u.data) :
    Resumed s m line dst t u := by
  have len : line.length ≤ 255 := ok.bound
  have lo := low flagged.mem h.stored.idle ok fr.mem
  refine ⟨⟨rep,?_,?_,?_,⟨fun i a b _ => lo i a b,?_⟩⟩,lo,?_,?_⟩
  · rw [high.base]
    change a.data.regs.X26 = _
    rw [sent.regs,prior.base,h.here.base]
  · rw [high.stack]
    change a.data.regs.SP = _
    rw [sent.regs,prior.stack]
    exact h.here.stack
  · rw [high.memory _ _ (by decide) (by decide)]
    exact High.read a.data 65936 262144
  · intro p n bound end' apart
    rw [high.memory _ _ bound end']
    have small : line.length < p.toNat := by omega
    exact (High.other (p:=65936) a.data 262144 _ (by decide) (by omega) apart.symm).trans
      ((sent.preserved _ _ small end').trans (prior.memory _ _ bound end'))
  · intro reg free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [fr.reg _ (by simp [free.1,free.2.1]),get_write,submit_get,flagged.reg _ (by simp [free.2.2]),get_write]
  · apply bytesAt.same _ fr.mem
    exact (input_bytes _ ok v).write (b:=0) (by simp;omega) (by decide : 876 < 65536) (.inr (by simp;omega))

end GWBasic.Proofs.Text.Answer
