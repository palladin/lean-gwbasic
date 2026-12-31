import GWBasic.Proofs.Text.Expression.Symbols.Heap.Plan

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active)
open Interactive.Entry (Frame get_put compared compared_ge get_compared)
open Interactive.Entry.Flow (head)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment)
open Spec (Code Datum Symbol)
open Temps (At)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc target : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData}
  {gas n a i j p last : Nat} {r : Fragment} {xs : Code} {b : UInt8} {st : Stack} {v : Datum}
  {sym : Symbol} {ix : List Nat} {bs : List UInt8} {dim : Bool}

namespace Heap

open Spec (Binding)
open Variables (occupied)
open ImageIndex (opcode codeSize)

variable {x : Word} {ptr off : Nat} {done : Action.Done (Binding × Nat)}

/-! Prove the unsigned free-space check agrees with the specification’s 60,300 byte limit before any write. -/

abbrev commitPC : Int64 := textpc%L.haveTop_16

theorem limit (a : Active w env shadow loc lines pc s m p) : s.get .X11 = .ofNat 64 (floor w) := by
  rw [floor,a.saved.table.used,←program_size]
  exact a.limit

theorem guardPath (pos : s.get .X19 = .ofNat 64 (ceiling env)) (endPos : s.get .X11 = .ofNat 64 (floor w))
    (amt : Amount sym ix s) (lim : Indices ix) (fit : Spec.textUsed w.lines + occupied env.bindings ≤ 60300) :
    ∃ t, Frame s t [.X0,.X19] ∧ (space w env sym ix → t.get .X19 = .ofNat 64 (start (fresh sym ix) env.bindings)) ∧
      Path 4 textpc%L.haveTop s (if space w env sym ix then commitPC else textpc%L.memoryError) t := by
  let z := s.put .X0 (s.get .X19 - (s.get .X11 <<< (0:Nat)))
  have cmp : (compared z .X0 (z.get .X16 <<< (0:Nat))).ge = true ↔ space w env sym ix := by
    have le := (amount sym lim).2
    rw [compared_ge,decide_eq_true_eq,BitVec.shiftLeft_zero]
    unfold z
    rw [get_put,ite_eq_right (by decide : XReg.X0 ≠ .X16),get_put,ite_eq_left rfl,
      BitVec.shiftLeft_zero,amt.bytes,pos,endPos,BitVec.le_def,BitVec.toNat_sub,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,ceiling,floor,space]
    omega
  simp only [z,BitVec.shiftLeft_zero] at cmp
  have p := steps% L.haveTop .. L.haveTop_8 from s
  by_cases ok : space w env sym ix
  case neg =>
    rw [ite_eq_right ok]
    rw [ite_eq_left (by simp;exact Bool.eq_false_iff.mpr (mt cmp.mp ok))] at p
    exact ⟨_,(Frame.refl.put (by decide)).cmp,fun h => False.elim (ok h),p.extend (by decide)⟩
  rw [ite_eq_left ok]
  rw [ite_eq_right (by simp;exact cmp.mpr ok)] at p
  have q := extendStep p (textstep%L.haveTop_12 _)
  refine ⟨_,by keep_registers,?_,q⟩
  intro _
  have top := (below ok).2
  simp [get_put,get_compared,pos,amt.bytes,←top,BitVec.ofNat_add,BitVec.add_sub_cancel]

theorem capacity (h : Top w env shadow r loc lines last target st n xs amountPC s m)
    (q : Query ptr dim sym ix s) (lim : Indices ix) (amt : Amount sym ix s) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last target st n xs
      (if space w env sym ix then commitPC else textpc%L.memoryError) t u ∧
      Query ptr dim sym ix t ∧ Amount sym ix t ∧
      t.get .X22 = .ofNat 64 (Variables.address env.bindings) ∧
      (space w env sym ix → t.get .X19 = .ofNat 64 (start (fresh sym ix) env.bindings)) ∧
      Console.cycle .terminal (gas+8) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have fit := h.active.saved.fits
  obtain ⟨a,ha,ka,ea⟩ := h.machine.assign (readHead h.machine.area.base h.active.saved.variables.head) (gas+7)
  let v := s.put .X22 (.ofNat 64 (Variables.address env.bindings))
  have fv : Frame s v [.X22] := Frame.refl.put (by decide)
  have old : v.get .X22 = .ofNat 64 (Variables.address env.bindings) := by simp [v,get_put]
  obtain ⟨z,fz,pos,pz⟩ := ceilingPath old (by omega)
  have fr : Frame s z [.X0,.X19,.X22] := (fv.weaken (by decide)).trans (fz.weaken (by decide))
  have am : Amount sym ix z := ⟨(fr.reg _ (by decide)).trans amt.bytes,
    (fr.reg _ (by decide)).trans amt.width,(fr.reg _ (by decide)).trans amt.height⟩
  obtain ⟨t,ft,top,pt⟩ := guardPath pos ((fr.reg _ (by decide)).trans (limit h.active)) am lim fit
  obtain ⟨g,u,le,hu,ku,eu⟩ := ha.walk (pz.add pt) gas
  have f := fr.trans (ft.weaken (by decide))
  exact ⟨g,t,u,le,h.move f hu (ka.trans ku),q.keep f,⟨(f.reg _ (by decide)).trans amt.bytes,
    (f.reg _ (by decide)).trans amt.width,(f.reg _ (by decide)).trans amt.height⟩,
    (ft.reg _ (by decide)).trans ((fz.reg _ (by decide)).trans old),top,ea.trans eu⟩

/-! A low halfword store updates two consecutive workspace bytes and leaves all high memory unchanged. -/

section
open Interactive.Entry (Writes)

theorem encode (fit : i < 65536) :
    (((BitVec.ofNat 64 i).take 32).take 16).toBytes 2 = littleEndian i 2 := by
  have eq : Int.ofBytes (littleEndian i 2) = i := by
    change Int.ofBytes [i.toUInt8,(i >>> 8).toUInt8] = _
    rw [Int.ofBytes_cons,Int.ofBytes_cons,Nat.shiftRight_eq_div_pow]
    change (0 * 256 + ((i / 2^8 % 256 : Nat) : Int)) * 256 + ((i % 256 : Nat) : Int) = _
    omega
  have trunc : ((BitVec.ofNat 64 i).take 32).take 16 = BitVec.ofInt 16 (Int.ofBytes (littleEndian i 2)) := by
    rw [eq,BitVec.ofInt_natCast,←BitVec.toNat_inj]
    simp [BitVec.take]
  rw [trunc,BitVec.toBytes,BitVec.toInt_ofInt]
  exact Int.toBytes_bmod_ofBytes 2 _ (by simp [littleEndian])

def store (d : MachineData) (p : Nat) (bs : List UInt8) :=
  {d with dmem := Mem.storeBytes d.dmem (.ofNat 64 p) bs}

theorem upper (d : MachineData) (fit : p+bs.length ≤ 65536) : CPU.PreservesUpper d (store d p bs) := by
  refine ⟨rfl,rfl,fun x n lo hi => ?_⟩
  apply loadBytes_disjoint
  all_goals first | omega | simp only [BitVec.toNat_ofNat];omega

theorem data (h : CPU.DataRep s d) (written : Writes s t p bs []) (fit : p+bs.length ≤ 65536)
    (flags : s.equal = t.equal ∧ s.ge = t.ge ∧ s.signedLT = t.signedLT) : CPU.DataRep t (store d p bs) := by
  refine ⟨fun r => (h.vars r).trans (written.reg _ (by simp)).symm,?_,h.equal.trans flags.1,
    h.ge.trans flags.2.1,h.signedLT.trans flags.2.2⟩
  intro x lt
  let i := x.toNat
  have eq : x = .ofNat 64 i := by simp [i]
  have small : i < 65536 := lt
  rw [eq,←small_mask small]
  have goal : Mem.loadBytes (store d p bs).dmem (.ofNat 64 i) 1 = some [t.read (.ofNat 64 i)] := by
    by_cases apart : i < p ∨ p+bs.length ≤ i
    · have buf : bytesAt s i [s.read (.ofNat 64 i)] := bytesAt.cons.mpr ⟨rfl,bytesAt.nil⟩
      have read := (bytesAt.cons.mp (written.preserve fit buf (by simp;omega) (by simp;omega))).1
      rw [read,store]
      dsimp only
      rw [loadBytes_disjoint _ _ _ _ _ (by rw [BitVec.toNat_ofNat];omega)
        (by rw [BitVec.toNat_ofNat];omega) (by simp only [BitVec.toNat_ofNat];omega)]
      exact single h small rfl
    obtain ⟨j,atIndex⟩ : ∃ j, i = p+j := ⟨i-p,by omega⟩
    rw [atIndex]
    have read := written.bytes fit j (by omega)
    rw [read,BitVec.ofNat_add]
    have get := loadBytes_written d.dmem bs (.ofNat 64 p) j 1 (by omega) (by omega)
    rw [List.drop_eq_getElem_cons (by omega : j < bs.length)] at get
    exact get
  rw [small_mask small]
  rw [CPU.State.read,small_mask small] at goal
  exact goal

end

/-! Verify the STRH and STRB instructions used to write the record header. -/

open Interactive.Entry (Writes)

theorem rawStore16 (rep : CPU.DataRep s d) (pos : s.get .X27 = .ofNat 64 p)
    (reg : XReg) (value : s.get reg = .ofNat 64 i) (limit : i < 65536)
    (fit : p+off+2 ≤ 65536) :
    Machine.cpu ImageIndex.code.labels ⟨d,pc⟩ ⟨.W32,.STRH reg (CPU.cell (.ofNat off))⟩ =
      .ok ⟨store d (p+off) (littleEndian i 2),pc+4⟩ := by
  have one := single rep (i:=p+off) (by omega) rfl
  have two := single rep (i:=p+off+1) (by omega) rfl
  rw [BitVec.ofNat_add] at two
  have both := join one two
  change Kraken.Effects.run 0 (.require_exec_access ⟨pc,pc+4⟩ (fun _ =>
    d.store (BitVec.ofInt 64 (((CPU.val d .X27).take 64).signed + (Int64.ofNat off).toInt))
      (w := .W16) (((CPU.val d reg).take 32).take 16) (fun u => .done ⟨u,pc+4⟩))) = _
  rw [Kraken.Effects.run,effective rep pos (by omega),rep.values,value]
  unfold Kraken.AArch64.MachineData.store Kraken.AArch64.MachineData.storeBytes
    Kraken.Effects.storeBytes Kraken.require_access
  rw [show Kraken.AArch64.MemWidth.W16.bytes = 2 from rfl,encode limit]
  erw [both]
  dsimp only
  split <;> rfl

theorem store16 (h : At n pc s m) (pos : s.get .X27 = .ofNat 64 p) (reg : XReg) (off : Nat)
    (fit : p+off+2 ≤ 65536) (value : s.get reg = .ofNat 64 i) (limit : i < 65536)
    (gas : Nat) (ins : opcode pc = ⟨.W32,.STRH reg (CPU.cell (.ofNat off))⟩ := by rfl)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ t u, Writes s t (p+off) (littleEndian i 2) [] ∧ At n (pc+4) t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let t := (s.write (.ofNat 64 (p+off)) i.toUInt8).write (.ofNat 64 (p+off+1)) (i >>> 8).toUInt8
  have writes : Writes s t (p+off) (littleEndian i 2) [] := ⟨rfl,fun _ _ => rfl⟩
  have rep : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have run := rawStore16 (pc:=pc) rep pos reg value limit fit
  rw [←ins] at run
  have updated := data rep writes fit ⟨rfl,rfl,rfl⟩
  have kept := upper (bs:=littleEndian i 2) (p:=p+off) m.data fit
  exact ⟨t,_,writes,⟨Zero.represents h.rep updated rfl valid,h.area.upper kept⟩,kept,
    Zero.internal gas h.rep run bound (by rw [ins];exact nofun)⟩

theorem store8 (h : At n pc s m) (pos : s.get .X27 = .ofNat 64 p) (reg : XReg) (off : Nat)
    (fit : p+off < 65536) (value : CPU.byte (s.get reg) = b)
    (gas : Nat) (ins : opcode pc = ⟨.W32,.STRB reg (CPU.cell (.ofNat off))⟩ := by rfl)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.write (.ofNat 64 (p+off)) b) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have rep : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have run : Machine.cpu ImageIndex.code.labels ⟨m.data,pc⟩ (opcode pc) =
      .ok ⟨store m.data (p+off) [b],pc+4⟩ := by
    rw [ins]
    apply Temps.storeByte (base:=.X27) (off:=Int64.ofNat off) rep _ value ⟨_,single rep fit rfl⟩
    rw [pos,BitVec.ofNat_add]
    change _ + BitVec.ofInt 64 (BitVec.ofNat 64 off).toInt = _
    rw [BitVec.ofInt_toInt]
  have updated := data rep (p:=p+off) (Writes.byte b) fit ⟨rfl,rfl,rfl⟩
  have kept := upper (bs:=[b]) (p:=p+off) m.data fit
  exact ⟨_,⟨Zero.represents h.rep updated rfl valid,h.area.upper kept⟩,kept,
    Zero.internal gas h.rep run bound (by rw [ins];exact nofun)⟩

end Heap
end GWBasic.Proofs.Text.Expression.Symbols
