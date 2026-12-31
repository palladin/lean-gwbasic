import GWBasic.Proofs.Text.Print.StringRow
import GWBasic.Proofs.Text.Print.Spacing
import GWBasic.Proofs.Text.Evaluation.Atom
import GWBasic.Proofs.Text.Expression.Coercion.Call
import GWBasic.Proofs.Text.Terminal.Value

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put located splitGas encoded)

/-! SPC writes the requested number of spaces and leaves the cursor on the same row unless reserving the item caused a wrap. -/

section
open Entry.Extended.Diagnostic (Message exec more)
open Kraken.AArch64 (MachineState MachineData)
open Terminal (Width)
open Evaluation (Focus)
open Spec (Code)
open Statement (Fragment)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {dst : Int64} {b : UInt8}
  {d : MachineData} {c : Char} {col len : Nat} {loc : Option Nat} {k : Action.Done Unit}
  {w shadow : Spec.Workspace} {env : Runtime} {lines : List Spec.Line} {stop : Nat} {xs : Code}
  {r : Fragment}

verify_text L.printSpaces .. L.printSpaces_44
verify_text L.spaceByte_8 .. L.spaceByte_16

theorem blanks (k : Nat) :
    encoded (String.ofList (List.replicate k ' ')) = List.replicate k 32 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,←List.singleton_append,String.ofList_append,Entry.encoded_append,ih]
    rfl

theorem renderedSpaces (k : Nat) :
    rendered (List.replicate k ' ') = List.replicate k 32 := by
  rw [rendered,List.map_replicate,show displayChar ' ' = ' ' from rfl,blanks]

private theorem space : Message textpc%L.spaceByte textpc%L.spaceByte_8 [32] := by emit_text_bytes

private def spacesAt (len : Nat) : Int64 :=
  if len = 0 then textpc%L.spaceByte_16 else textpc%L.spaceByte

private theorem spaceLoop (value : s.get .X6 = .ofNat 64 len) (small : len ≤ 255) :
    ∃ t, Frame s t [.X0,.X6,.X30] ∧ exec (1+5*len) (spacesAt len) s =
      output (List.replicate len 32) (exec 0 textpc%L.nextItem t) := by
  induction len generalizing s with
  | zero =>
    exact ⟨s,.refl,more (textstep%L.spaceByte_16 s) (gas:=0)⟩
  | succ len ih =>
    obtain ⟨a,fr,run⟩ := space s (1+5*len+2)
    let t := a.put .X6 (a.get .X6-1)
    have v : t.get .X6 = .ofNat 64 len := by
      rw [show t.get .X6 = a.get .X6-1 by simp [t,get_put],fr.reg _ (by decide),value,BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have test : (t.get .X6 != 0) = true ↔ len ≠ 0 := by
      rw [v,bne_iff_ne];exact not_congr (Entry.Store.ofNat_eq (y:=0) (by omega) (by decide))
    have step : exec (1+5*len+2) textpc%L.spaceByte_8 a = exec (1+5*len) (spacesAt len) t := by
      rw [more (textstep%L.spaceByte_8 _),more (textstep%L.spaceByte_12 t)]
      simp only [test,spacesAt,ne_eq,ite_not]
    obtain ⟨u,last,eq⟩ := ih v (by omega)
    refine ⟨u,((fr.weaken (by decide)).put (by decide)).trans last,?_⟩
    rw [show spacesAt (len+1) = textpc%L.spaceByte by simp [spacesAt],
      show 1+5*(len+1) = 1+5*len+2+3*([32] : List UInt8).length by simp;omega,
      run,step,eq,List.replicate_succ]
    rfl

theorem spacesOut (value : s.get .X6 = .ofNat 64 len) (small : len ≤ 255) :
    ∃ k t, k ≤ 1277 ∧ Frame s t [.X0,.X6,.X30] ∧ exec k textpc%L.printSpaces_44 s =
      output (List.replicate len 32) (exec 0 textpc%L.nextItem t) := by
  have zero : (s.get .X6 == 0) = true ↔ len = 0 := by
    rw [value,beq_iff_eq];exact Entry.Store.ofNat_eq (y:=0) (by omega) (by decide)
  by_cases eq : len = 0
  · refine ⟨1,s,by decide,.refl,?_⟩
    rw [more (textstep%L.printSpaces_44 s),ite_eq_left (zero.mpr eq),eq]
    rfl
  obtain ⟨t,fr,run⟩ := spaceLoop value small
  rw [spacesAt,ite_eq_right eq] at run
  exact ⟨1+5*len+1,t,by omega,fr,by rw [more (textstep%L.printSpaces_44 s),ite_eq_right (mt zero.mp eq),run]⟩

theorem spaceRow (h : Focus w env shadow r loc lines stop n xs textpc%L.printSpaces_36 s m)
    (value : s.get .X17 = .ofNat 64 len) (small : len ≤ 255) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Focus w
      (moved env env.width len (Width.range (Terminal.widthOf h.active.saved.persistent)))
      shadow r loc lines stop n xs textpc%L.nextItem t u ∧
      Console.cycle .terminal (gas+1306) (.running none m) = output (beforeRow env.width env.column len)
        (output (List.replicate len 32) (Console.cycle .terminal g (.running none u))) := by
  let a := s.put .X6 (s.get .X17)
  have f : Frame s a itemRegs := Frame.refl.put (by decide)
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.printSpaces_36 _) (gas+1305)
  have cfg := Terminal.widthOf h.active.saved.persistent
  obtain ⟨j,c,d,le,fc,hc,atCol,kd,ed⟩ := beginItem hb (cfg.keep kb)
    (col:=env.column) (len:=len) (by simp [get_put,h.active.column]) (by simp [get_put,value])
    env.bound (by omega) (dst:=textpc%L.printSpaces_44) (textstep%L.printSpaces_40 _) (gas+1277)
  have count : c.get .X6 = .ofNat 64 len := (fc.reg _ (by decide)).trans (by simp [get_put,value])
  obtain ⟨i,t,cost,ft,path⟩ := spacesOut count small
  obtain ⟨g,rfl⟩ := splitGas j i
  obtain ⟨u,last,ku,eu⟩ := emitted hc.rep path g
  have all := f.trans ((fc.weaken (by decide)).trans (ft.weaken (by decide)))
  have final := h.update all ⟨last,hc.area.upper ku⟩ (kb.trans (kd.trans ku)) _
    (bounded (Width.range cfg) env.bound) ((ft.reg _ (by decide)).trans atCol)
  exact ⟨g,t,u,by omega,final,by rw [eb,ed,eu]⟩

end

/-! Each item consumes at least one source token. Reserve an extra 10000 instructions per remaining token to display the value and return to the list. -/

open Kraken.AArch64 (MachineState MachineData)
open Spec.Session (perform)
open Evaluation (Focus)
open Spec (Code spaces)
open Statement (Fragment)
open Entry.Flow (size)
open Expression (args rest budget Success Top Consumed)

variable {m u : MachineState} {s t : CPU.State} {gas n : Nat} {pc dst : Int64} {b : UInt8}
  {d e : MachineData} {c : Char} {loc : Option Nat} {w shadow : Spec.Workspace} {env : Runtime}
  {lines : List Spec.Line} {stop : Nat} {xs ys : Code} {r : Fragment} {P : Invariant}
  {pending : Spec.Pending} {steps : List Nat} {raw : Code} {trailing : Bool}

def cost (xs : Code) := budget {} xs+10000*(args xs).length+10000

theorem base : 2338135 ≤ cost xs := by unfold cost budget; omega

theorem paid (used : Consumed xs ys) : cost ys+510000 ≤ cost xs := by
  have := used.shorter
  have := used.bytes
  unfold cost budget
  omega

def itemPC (trailing : Bool) : Int64 := if trailing then textpc%L.nextItem else textpc%L.itemEnd

def ListOK (P : Invariant) (steps : List Nat) : Prop :=
  ∀ {w env shadow r loc lines stop n xs s m gas} (trailing : Bool),
    Focus w env shadow r loc lines stop n xs (itemPC trailing) s m →
    (args xs).length ≤ steps.length → (pending : Spec.Pending) → cost xs ≤ gas →
    Matches (Related P) (perform .terminal (env.state w pending) loc env
       (loop w env.width steps (args xs) trailing) (Evaluation.resume loc lines (rest xs)))
       (Console.cycle .terminal gas (.running none m))

private theorem credit (a b : Nat) (h : a+10000*b+10000 ≤ gas+400) :
    a+(10000*b+9500)+67 ≤ gas := by
  rw [←Nat.add_assoc,Nat.add_assoc (a+10000*b)]
  generalize a+10000*b = c at h ⊢
  omega

/-- Reading an operand pays for its display and keeps enough fuel for the remaining items. -/
theorem readItem (h : Focus w env shadow r loc lines stop n xs pc s m)
    (trim : spaces raw = args xs) (pending : Spec.Pending) (done : Success)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.atom (s.put .X30 dst.toUInt64.toBitVec)))
    (enough : cost xs ≤ gas+400)
    (cont : ∀ {e ys t u count d g}, Consumed xs ys →
      Top w e shadow r loc lines stop dst
        {Evaluation.outer env s m.data with credit := 10000*(args xs).length+9500}
        count ys dst t u → Expression.ValueAt 0 count t u.data d → e.width = env.width →
      cost ys + 9459 ≤ g →
      Matches (Related P) (done e (e.state w pending) (d,args ys))
        (Console.cycle .terminal g (.running none u)))
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (Spec.Expression.read w raw) done)
      (Console.cycle .terminal gas (.running none m)) := by
  refine Evaluation.atomWithCredit (gas:=gas) (10000*(args xs).length+9500) h pending done trim bl
    (credit _ _ enough) ?_ plain
  intro e ys t u count d g used top result pay
  change 2328135+(10000*(args xs).length+9500)+500000*(args ys).length+5*size ys ≤ g+41 at pay
  apply cont used top result (Terminal.width_kept (top.saved.history _ _ rfl).1)
  have := used.shorter
  change 2328135+0+500000*(args ys).length+5*size ys+10000*(args ys).length+10000+9459 ≤ g
  omega

end GWBasic.Proofs.Text.Print
