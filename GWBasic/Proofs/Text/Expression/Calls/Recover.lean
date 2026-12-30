import GWBasic.Proofs.Text.Expression.Calls.Load

/-! Restore an expression after a call. Stack bytes may differ, but every saved operand and all BASIC data survive. -/

namespace GWBasic.Proofs.Text.Expression.Calls

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Temps (At Area)
open ImageIndex (opcode codeSize)
open Machine (reg)

variable {s t : CPU.State} {m u : MachineState} {d e f : MachineData}
  {p q off n cap gas : Nat} {pc dst : Int64} {x y : Word} {r a b : XReg}

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r' : Statement.Fragment} {xs : Spec.Code} {next : Int64}
  {rs : List XReg}


theorem Preserved.lower (h : Preserved cap d e) (i : Word) (k : Nat) (lo : 65536 ≤ i.toNat)
    (hi : i.toNat+k ≤ 196608) : Mem.loadBytes e.dmem i k = Mem.loadBytes d.dmem i k :=
  h.memory i k lo (by omega) (.inl hi)

theorem Preserved.persistent (h : Preserved cap d e) (after : Space e p) (pers : Persistent env d) :
    Persistent env e := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold Zero.Mapped
    rw [h.lower _ _ (by decide) (by decide)]
    exact pers.scratch
  · intro i range
    obtain ⟨v,read⟩ := pers.mapped i range
    have := range.2.1
    by_cases q : i.toNat < 196608
    · exact ⟨v,(h.lower _ _ range.1 (by omega)).trans read⟩
    exact after.mapped _ (by omega) (by omega)
  · obtain ⟨le,unique,count,ls,permutation,slots⟩ := pers.guest
    refine ⟨le,unique,(h.lower _ _ (by decide) (by decide)).trans count,ls,permutation,?_⟩
    intro j lt
    have bound := permutation.length_eq
    obtain ⟨fit,read⟩ := slots j lt
    refine ⟨fit,?_⟩
    rw [h.lower _ _ (by rw [BitVec.toNat_ofNat];omega) (by rw [BitVec.toNat_ofNat];omega),
      h.lower _ _ (by rw [BitVec.toNat_ofNat];omega) (by rw [BitVec.toNat_ofNat];omega)]
    exact read
  · have eq := h.lower 65960 8 (by decide) (by decide)
    exact pers.width.imp (fun a => ⟨a.1,eq.trans a.2⟩) (fun a => ⟨a.1,eq.trans a.2⟩)
  · exact (h.lower _ _ (by decide) (by decide)).trans pers.bar

theorem Preserved.string {str : String} (h : Preserved cap d e) (slot : StringAt d x str) :
    StringAt e x str := by
  have pos := address_eq slot.slot
  have le := slot.slot
  refine ⟨le,slot.short,slot.bytes,?_,?_⟩
  · rw [h.lower _ _ (by omega) (by omega)]
    exact slot.length
  · intro j bound
    have size : j < str.length := by simpa [Variables.chars,String.length_toList] using bound
    have limit := slot.short
    rw [h.lower _ _ (by rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega)
      (by rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega)]
    exact slot.chars j bound

theorem Preserved.frames {slots} (k : Preserved cap d e)
    (before : Stack.Native cap slots d) : Stack.Native cap slots e := by
  refine ⟨before.lower,before.upper,before.aligned,?_⟩
  intro i v mem
  obtain ⟨lo,hi,read⟩ := before.saved i v mem
  have := before.lower
  refine ⟨lo,hi,?_⟩
  rw [k.memory] <;> first | exact read | rw [BitVec.toNat_ofNat];omega

theorem Preserved.activeAt {before : Nat} (k : Preserved cap m.data u.data)
    (h : Active w env shadow loc lines pc s m before) (fr : Frame s t rs)
    (after : At n next t u) (sp : Space u.data p)
    (col : Nat) (bound : col ≤ 80) (pos : t.get .X13 = .ofNat 64 col)
    (curr : XReg.X9 ∉ rs := by decide) (limit : XReg.X11 ∉ rs := by decide)
    (mode : XReg.X24 ∉ rs := by decide) (number : XReg.X12 ∉ rs := by decide)
    (base : XReg.X10 ∉ rs := by decide) :
    Active w (env.move col bound) shadow loc lines next t u p := by
  have lim := (fr.reg _ limit).trans h.limit
  have mem := h.saved
  have vars : Variables env t u.data := mem.variables.keep
    (fun _ _ _ => by rw [CPU.State.read,fr.mem];rfl)
    (k.lower _ _ (by decide) (by decide)) (k.lower _ _ (by decide) (by decide))
  have stack : u.data.regs.SP = UInt64.ofNat p := UInt64.toBitVec_inj.mp sp.pointer
  have live : Live w env shadow next t u p :=
    ⟨⟨mem.table,mem.cells,mem.fits,k.persistent sp mem.persistent,vars⟩,
      Interactive.Entry.transfer h.stored fr.mem (fr.reg _ curr)
        (by rw [←Interactive.program_size];exact lim),
      lim,⟨after.rep,after.area.base,stack,(k.lower _ _ (by decide) (by decide)).trans h.here.slot,
        ⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩⟩
  exact ⟨live,h.origin.keep (fr.reg _ mode) (fr.reg _ number) (fr.reg _ base),pos,h.frames.same fr.mem⟩

theorem Preserved.active {before : Nat} (k : Preserved cap m.data u.data)
    (h : Active w env shadow loc lines pc s m before) (fr : Frame s t rs)
    (after : At n next t u) (sp : Space u.data p)
    (curr : XReg.X9 ∉ rs := by decide) (limit : XReg.X11 ∉ rs := by decide)
    (mode : XReg.X24 ∉ rs := by decide) (number : XReg.X12 ∉ rs := by decide)
    (base : XReg.X10 ∉ rs := by decide) (column : XReg.X13 ∉ rs := by decide) :
    Active w env shadow loc lines next t u p :=
  k.activeAt h fr after sp env.column env.bound ((fr.reg _ column).trans h.column) curr limit mode number base

theorem recoverAt (h : Top w env shadow r' loc lines last dst st n xs pc s m)
    (fr : Frame s t rs) (after : At n next t u) (sp : Space u.data st.sp) (k : Preserved st.sp m.data u.data)
    (col : Nat) (bound : col ≤ 80) (pos : t.get .X13 = .ofNat 64 col)
    (curr : XReg.X9 ∉ rs := by decide) (limit : XReg.X11 ∉ rs := by decide)
    (mode : XReg.X24 ∉ rs := by decide) (number : XReg.X12 ∉ rs := by decide)
    (base : XReg.X10 ∉ rs := by decide)
    (stk : XReg.X6 ∉ rs := by decide) (ret : XReg.X28 ∉ rs := by decide)
    (ptr : XReg.X4 ∉ rs := by decide) (val : XReg.X1 ∉ rs := by decide) (two : XReg.X2 ∉ rs := by decide) :
    Top w (env.move col bound) shadow r' loc lines last dst st n xs next t u := by
  refine ⟨h.ok,h.input,h.source.keep fr base mode number,k.activeAt h.active fr after sp col bound pos curr limit mode number base,
    Control.Reference.keep h.cursor fr ptr val,after.area.count,h.capacity,
    ⟨h.stack.bytes.same fr.mem,(fr.reg _ stk).trans h.stack.top,h.stack.floor,?_,
      k.frames h.stack.native⟩,h.room,?_,h.depth,h.saved.keep (fr.reg _ two) k.fields (.same fr.mem)⟩
  · intro i str mem
    obtain ⟨le,before⟩ := h.stack.saved i str mem
    exact ⟨le,k.string before⟩
  · unfold CPU.returnPC;rw [fr.reg _ ret];exact h.link

theorem recover (h : Top w env shadow r' loc lines last dst st n xs pc s m)
    (fr : Frame s t rs) (after : At n next t u) (sp : Space u.data st.sp) (k : Preserved st.sp m.data u.data)
    (curr : XReg.X9 ∉ rs := by decide) (limit : XReg.X11 ∉ rs := by decide)
    (mode : XReg.X24 ∉ rs := by decide) (number : XReg.X12 ∉ rs := by decide)
    (base : XReg.X10 ∉ rs := by decide) (column : XReg.X13 ∉ rs := by decide)
    (stk : XReg.X6 ∉ rs := by decide) (ret : XReg.X28 ∉ rs := by decide)
    (ptr : XReg.X4 ∉ rs := by decide) (val : XReg.X1 ∉ rs := by decide) (two : XReg.X2 ∉ rs := by decide) :
    Top w env shadow r' loc lines last dst st n xs next t u :=
  recoverAt h fr after sp k env.column env.bound ((fr.reg _ column).trans h.active.column)
    curr limit mode number base stk ret ptr val two

end GWBasic.Proofs.Text.Expression.Calls
