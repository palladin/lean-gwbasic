import GWBasic.Proofs.Text.Expression.Next

/-! The skipSpace entry recomputes the lookahead at the current
address. The value in X1 at entry can be stale. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Interactive.Entry (afterSpaces leading inspect read_put)
open Statement (Changes)
open Control.Path (exec more nextRegs)
open Temps (At)

variable {bs : List UInt8} {b : UInt8} {rs : List XReg}

structure PointerAt (last : Nat) (bs : List UInt8) (s : CPU.State) : Prop where
  fits : last < 65536
  size : bs.length ≤ last
  data : bytesAt s (last-bs.length) (bs++[0])
  ptr : s.get .X4 = .ofNat 64 (last-bs.length)

theorem PointerAt.keep (h : PointerAt last bs s) (fr : Frame s t rs)
    (ptr : XReg.X4 ∉ rs := by decide) : PointerAt last bs t :=
  ⟨h.fits,h.size,h.data.same fr.mem,(fr.reg _ ptr).trans h.ptr⟩

theorem PointerAt.drop (cur : Cursor last (b::bs) s) :
    PointerAt last bs (s.put .X4 (s.get .X4 + 1)) := by
  have n := cur.size
  rw [List.length_cons] at n
  have eq : last - (b::bs).length + 1 = last - bs.length := by rw [List.length_cons];omega
  refine ⟨cur.fits,by omega,?_,?_⟩
  · rw [←eq];exact (bytesAt.cons.mp cur.data).2.same rfl
  · rw [get_put,ite_eq_left rfl,cur.ptr,←eq,BitVec.ofNat_add];rfl

theorem PointerAt.cursor (h : PointerAt last bs s) : Cursor last bs (inspect s) := by
  have fr : Frame s (inspect s) Changes := by unfold inspect;keep_registers
  have first : s.read (.ofNat 64 (last-bs.length)) = bs.headD 0 := by
    cases bs <;> exact (bytesAt.cons.mp h.data).1
  refine ⟨h.fits,h.size,h.data.same fr.mem,?_,?_⟩
  · simp [inspect,Interactive.Entry.get_compared,get_put];exact h.ptr
  · simp only [inspect,Interactive.Entry.get_compared,get_put,ite_true,h.ptr,
      small_mask (show last - bs.length < 65536 by have := h.fits;omega),first]

/-- The same assembly loop is used after a literal and after a
numeric load. The caller chooses its proof boundary. -/
structure SpaceSteps (go : Nat → Int64 → CPU.State → Block.Trace) : Prop where
  read : ∀ g s, go (g+4) textpc%L.skipSpace s =
    go g (if (inspect s).equal then textpc%L.nextChar else textpc%L.skipSpace_16) (inspect s)
  advance : ∀ g s, go (g+1) textpc%L.nextChar s = go g textpc%L.skipSpace (s.put .X4 (s.get .X4+1))
  leave : ∀ g s, go (g+1) textpc%L.skipSpace_16 s = go g (CPU.returnPC s .X30) s

macro "space_checks " step:ident : tactic => `(tactic| (
  constructor
  · intro g s
    rw [$step:ident (textstep%Control.Path.L.skipSpace _),$step:ident (textstep%Control.Path.L.skipSpace_4 _),
      get_put,ite_eq_left rfl,read_put,$step:ident (textstep%Control.Path.L.skipSpace_8 _),
      $step:ident (textstep%Control.Path.L.skipSpace_12 _)]
    rfl
  · intro g s; exact $step:ident (textstep%Control.Path.L.nextChar s)
  · intro g s; exact $step:ident (textstep%Control.Path.L.skipSpace_16 s)))

theorem runSpaces {go} {bs : List UInt8} {s : CPU.State} (checked : SpaceSteps go) (h : PointerAt last bs s) (gas : Nat) :
    ∃ t, Frame s t Changes ∧ Cursor last (afterSpaces bs) t ∧
      go (gas+5+leading bs*5) textpc%L.skipSpace s = go gas (CPU.returnPC s .X30) t := by
  let a := inspect s
  have fr : Frame s a Changes := by unfold a inspect;keep_registers
  have eq : (inspect s).equal = true ↔ bs.headD 0 = 32 := by
    change (a.get .X1 == 32) = true ↔ _
    rw [show a.get .X1 = CPU.widen (bs.headD 0) from h.cursor.head,beq_iff_eq]
    exact Interactive.Entry.Scan.byte_eq (v := 32)
  by_cases space : bs.headD 0 = 32
  · cases bs with
    | nil => contradiction
    | cons c bs =>
      change c = 32 at space
      subst c
      let d := a.put .X4 (a.get .X4 + 1)
      have fd : Frame s d Changes := fr.put (by decide)
      obtain ⟨t,keep,last,run⟩ := runSpaces checked (PointerAt.drop h.cursor) gas
      rw [show CPU.returnPC d .X30 = CPU.returnPC s .X30 from fd.ret] at run
      refine ⟨t,fd.trans keep,last,?_⟩
      have le : leading (32::bs) = leading bs + 1 := by simp [leading]
      rw [le,show gas+5+(leading bs+1)*5 = gas+5+leading bs*5+1+4 by omega,checked.read,
        ite_eq_left (eq.mpr rfl),checked.advance]
      exact run
  · have same : afterSpaces bs = bs ∧ leading bs = 0 := by
      cases bs with
      | nil => exact ⟨rfl,rfl⟩
      | cons c bs => change c ≠ 32 at space;simp [afterSpaces,leading,space]
    refine ⟨a,fr,by rw [same.1];exact h.cursor,?_⟩
    rw [same.2,show gas+5+0*5 = gas+1+4 by omega,checked.read,ite_eq_right (mt eq.mp space),
      checked.leave,fr.ret]
termination_by bs.length

theorem PointerAt.skip (h : PointerAt last bs s) (gas : Nat) :
    ∃ t, Frame s t Changes ∧ Cursor last (afterSpaces bs) t ∧
      exec (gas+5+leading bs*5) textpc%L.skipSpace s = exec gas (CPU.returnPC s .X30) t :=
  runSpaces (by space_checks more) h gas

theorem Temps.At.skip (h : At n pc s m) (valid : Tokens xs) (cur : PointerAt last (packed xs) s)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.skipSpace
      (s.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (ordinary : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, Frame s t nextRegs ∧ At n dst t u ∧ Cursor last (packed (spaces xs)) t ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+6+leading (packed xs)*5) (.running none m) =
        Console.cycle .terminal gas (.running none u) := by
  let a := s.put .X30 dst.toUInt64.toBitVec
  have fr : Frame s a [.X30] := Frame.refl.put (by decide)
  have link : CPU.returnPC a .X30 = dst := by unfold CPU.returnPC a;rw [get_put,ite_eq_left rfl]
  obtain ⟨t,ft,ptr,run⟩ := (cur.keep fr).skip 0
  rw [link] at run
  rw [valid.bytes] at ptr
  have path := (more (gas := 0+5+leading (packed xs)*5) bl
    (by simp [Control.Path.region,ordinary])).trans run
  obtain ⟨u,last,k,same⟩ := h.path path gas
  rw [show gas+(0+5+leading (packed xs)*5+1) = gas+6+leading (packed xs)*5 by omega] at same
  exact ⟨t,u,(fr.weaken (by decide)).trans (ft.weaken (by decide)),last,ptr,k,same⟩


end GWBasic.Proofs.Text.Expression
