import GWBasic.Proofs.Text.Print.Using.Begin
import GWBasic.Proofs.Text.Print.Using.Values
import GWBasic.Proofs.Text.Evaluation.Check
import GWBasic.Proofs.Text.Print.Special

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq splitGas)
open Expression (Path args rest address StringAt)
open Kraken.AArch64 (MachineState MachineData XReg)
open Expression.Calls (Space Slot)
open Spec.Text (Field)
open ImageIndex (opcode)
open Entry.Flow (head size)
open Statement (Fragment)
open Expression.Temps (skipCost)
open Spec (Code Datum)
open Spec.Session (perform)
open Evaluation (Focus)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k width : Nat} {dst : Int64} {b : UInt8}
  {rs : List XReg} {cs : List Char} {c : Char} {v : Spec.Value} {d e : MachineData} {p q : Word}
  {z : Nat} {a : CPU.State} {fmt : Field} {pat : Pattern} {off : Nat} {str : String}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {stop : Nat} {xs ys raw tail : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {mask : String}

/-! Enter the format frame, save the first literal pointer, and locate the first hash within the mask's length byte. -/

theorem allocate (h : Focus w env shadow r loc lines stop n xs textpc%L.usingCommand_28 s m) (gas : Nat) :
    ∃ u, View w env shadow r loc lines stop n xs textpc%L.usingCommand_32 s u ∧
      Expression.Calls.Preserved 262144 m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have space : Space m.data 262144 := by
    refine ⟨by rw [h.active.here.stack];rfl,by decide,by decide,by decide,?_⟩
    intro i lo hi
    exact h.active.saved.persistent.mapped i (by unfold StableRange;omega)
  have op : opcode textpc%L.usingCommand_28 = Expression.Calls.push 64 := rfl
  obtain ⟨u,last,stack,k,_,eq⟩ := Expression.Calls.adjust (cap:=262144) (q:=sp) h.machine space
    (by decide) (by decide) (by decide)
    (by rw [op];exact Expression.Calls.sub (off:=64) space (by decide) _) gas
  exact ⟨u,⟨h.ok,h.input,h.source,k.active h.active (rs:=[]) .refl last stack,h.cursor,last.area.count,h.capacity⟩,k,eq⟩

theorem saveBase (h : Focus w env shadow r loc lines stop n xs textpc%L.usingCommand_28 s m)
    (slot : StringAt m.data p mask) (ptr : s.get .X17 = address p)
    (size : s.get .X3 = .ofNat 64 mask.length) (gas : Nat) :
    ∃ t u, View w env shadow r loc lines stop n xs textpc%L.maskPrefix t u ∧
      StringAt u.data p mask ∧ Slot u.data sp (address p+1) ∧ t.get .X17 = address p+1 ∧
      t.get .X5 = address p+1 ∧ Window t u.data mask.toList ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,ha,ka,ea⟩ := allocate h (gas+4)
  obtain ⟨b,hb,kb,eb⟩ := ha.machine.step (textstep%L.usingCommand_32 _) (gas+3)
  let t1 := s.put .X17 (s.get .X17+1)
  have f : Frame s t1 [.X17] := Frame.refl.put (by decide)
  have start := ha.move f hb kb
  obtain ⟨d,hd,stack,kd,base,_,ed⟩ := Expression.Calls.saveWord start.machine start.stack (.reg .X17) 0
    (cap:=262144) (by decide) (by decide) (gas+2)
  have here := start.same hd stack kd
  rw [Expression.Calls.value,show t1.get .X17 = address p + 1 by simp [t1,get_put,ptr]] at base
  obtain ⟨e,he,ke,ee⟩ := hd.step (textstep%L.usingCommand_40 _) (gas+1)
  obtain ⟨u,last,ku,eu⟩ := he.step (textstep%L.usingCommand_44 _) gas
  simp only [BitVec.shiftLeft_zero,get_put,reduceCtorEq,ite_false] at last
  let t := (t1.put .X5 (t1.get .X17)).put .X3 (t1.get .X3+t1.get .X17)
  have ft : Frame t1 t [.X5,.X3] := (Frame.refl.put (by decide)).put (by decide)
  have k := ke.trans ku
  have res := (kd.string ((ka.string slot).keep kb)).keep k
  have pos : t.get .X5 = address p+1 := by simp [t,t1,get_put,ptr]
  refine ⟨t,u,here.move ft last k,res,base.keep (by decide) k (by decide),
    by simp [t,t1,get_put,ptr],pos,⟨?_,?_,?_⟩,by rw [ea,eb,ed,ee,eu]⟩
  · rw [pos];exact buffer res
  · simp only [t,t1,get_put,ite_true,reduceCtorEq,ite_false,size,String.length_toList]
    exact BitVec.add_comm _ _
  rw [String.length_toList];exact slot.short

/-! Use the saved pattern on all remaining expressions. The first call is mandatory even if there are no tokens after the semicolon. -/

theorem enterValues (h : View w env shadow r loc lines stop n (.char ';'::xs) textpc%L.maskEnd_24 s m)
    (res : Resident pat n m.data) (enough : cost (.char ';'::xs) ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (repeatField w env.width pat.fmt (args xs))
      (Evaluation.resume loc lines (rest (.char ';'::xs))))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨input,used,_⟩ := h.input.punct (by decide)
  have := paid used
  have := Evaluation.skipNext h.input.toTail
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost xs)
  obtain ⟨t,u,ku,last,eq⟩ := h.advance input used (dst:=textpc%L.usingItem) (textstep%L.maskEnd_24 _) j
  rw [eq,repeatField,←Expression.trimmed h.input.toTail.toTokens.tail,←used.next]
  apply valuesCorrect _ last (res.keep ku) _ pending (by omega)
  rw [List.length_range']
  have := used.shorter
  rw [(h.input.punct (by decide)).2.2,List.length_cons] at this
  omega

theorem parse (h : Focus w env shadow r loc lines stop n (.char ';'::xs) textpc%L.usingCommand_28 s m)
    (slot : StringAt m.data p mask) (old : p.toNat < n) (ptr : s.get .X17 = address p)
    (size : s.get .X3 = .ofNat 64 mask.length) (enough : cost (.char ';'::xs) + 6000 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (Spec.Text.field mask)
      (fun e st fmt => perform .terminal st loc e (repeatField w env.width fmt (args xs))
        (Evaluation.resume loc lines (rest (.char ';'::xs)))))
      (Console.cycle .terminal gas (.running none m)) := by
  have := slot.short
  have := Print.base (xs:=.char ';'::xs)
  obtain ⟨j,rfl⟩ := splitGas gas 5
  obtain ⟨a,b,ha,res,saved,origin,initial,win,eb⟩ := saveBase h slot ptr size j
  have := win.short
  obtain ⟨l,rfl⟩ := splitGas j (7*mask.toList.length+2)
  obtain ⟨g,c,d,lo,fc,hc,buf,pos,kd,ed⟩ := margin ha.machine win l
  have ready := ha.move fc hc kd
  rw [eb,ed,parseMask]
  rcases found mask.toList with missed | ⟨cs,hit⟩
  · rw [ite_eq_left missed] at ready ⊢
    exact ready.active.fail Control.Repair.correction .illegal pending (by omega)
  have valid : atField mask.toList ≠ [] := by rw [hit];simp
  rw [ite_eq_right valid] at ready ⊢
  obtain ⟨i,rfl⟩ := splitGas g 4095
  rw [initial] at pos
  obtain ⟨z,t,u,low,last,both,wide,frac,eu⟩ := parseRun ready (res.keep kd)
    (saved.keep (by decide) kd (by decide)) ((fc.reg _ (by decide)).trans origin) pos buf hit i
  rw [eu]
  by_cases ok : fieldWidth (atField mask.toList) ≤ 24
  · rw [ite_eq_left ok] at last ⊢
    obtain ⟨y,rfl⟩ := splitGas z 1
    obtain ⟨v,start,pat,ev⟩ := storeFormat last both old ok wide frac y
    rw [ev]
    have run := enterValues (pending:=pending) (P:=P) (gas:=y) start pat (by omega)
    rw [show (pattern p mask ok).fmt = formatOf mask.toList from rfl] at run
    exact run
  rw [ite_eq_right ok] at last ⊢
  exact last.active.fail Control.Repair.correction .illegal pending (by omega)

/-! An empty mask is rejected before the semicolon test. A nonempty mask is parsed only after a semicolon. -/

theorem separator (h : Focus w env shadow r loc lines stop n xs textpc%L.usingCommand_20 s m)
    (slot : StringAt m.data p mask) (old : p.toNat < n) (ptr : s.get .X17 = address p)
    (size : s.get .X3 = .ofNat 64 mask.length) (nonempty : mask.isEmpty = false)
    (enough : cost xs + 6002 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (startList w env.width mask (args xs))
      (Evaluation.resume loc lines (rest xs)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.usingCommand_20 _) (j+1)
  let a := compared s .X1 59
  obtain ⟨u,last,k,eq⟩ := hb.step (textstep%L.usingCommand_24 a) j
  have cmp : (!a.equal) = true ↔ head xs ≠ 59 := by
    rw [Bool.not_eq_true',compared_eq,beq_eq_false_iff_ne,h.cursor.head]
    exact not_congr (Entry.Scan.byte_eq (v:=59))
  simp only [cmp,ite_not] at last
  have fr : Frame s a [] := Frame.refl.cmp
  have ready := h.move fr last (kb.trans k)
  rw [eb,eq]
  delta startList
  rw [nonempty]
  by_cases hit : head xs = 59
  · rw [ite_eq_left hit] at ready
    obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ';'::ts := Control.Path.symbol h.input.toTail.toTokens hit
    rw [(h.input.punct (by decide)).2.2]
    have run := parse (P:=P) (pending:=pending) (gas:=j) ready (slot.keep (kb.trans k)) old
      ((fr.reg _ (by decide)).trans ptr) ((fr.reg _ (by decide)).trans size) (by omega)
    simp only [Action.bind]
    exact run
  rw [ite_eq_right hit] at ready
  have no : ¬∃ ts, args xs = .char ';'::ts := mt (h.input.toTail.toTokens.begins 59).mpr hit
  have := Print.base (xs:=xs)
  split
  · rename_i ts e;exact (no ⟨ts,e⟩).elim
  exact ready.active.syntaxError Control.Repair.correction pending (by omega)

theorem checkMask (h : Focus w env shadow r loc lines stop n xs textpc%L.usingCommand_16 s m)
    (slot : StringAt m.data p mask) (old : p.toNat < n) (ptr : s.get .X17 = address p)
    (size : s.get .X3 = .ofNat 64 mask.length) (enough : cost xs + 6003 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (startList w env.width mask (args xs))
      (Evaluation.resume loc lines (rest xs)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 1
  obtain ⟨u,last,k,eq⟩ := h.machine.step (textstep%L.usingCommand_16 s) j
  simp only [Terminal.zero (by have := slot.short;omega) size] at last
  have ready := h.move (rs:=[]) .refl last k
  rw [eq]
  by_cases z : mask.length = 0
  · rw [ite_eq_left z] at ready
    have := Print.base (xs:=xs)
    delta startList
    rw [show mask.isEmpty = true by simpa using z]
    exact ready.active.fail Control.Repair.correction .illegal pending (by omega)
  rw [ite_eq_right z] at ready
  exact separator ready (slot.keep k) old ptr size (by simpa using z) (by omega)

/-! PRINT USING from the mask expression to the next statement. Both direct execution and stored programs use this case. -/

theorem maskValue {x : Datum} (h : Focus w env shadow r loc lines stop n xs textpc%L.usingCommand_8 s m)
    (value : Expression.ValueAt 0 n s m.data x) (enough : cost xs + 6010 ≤ gas) :
    Matches (Related P) (maskRead w env.width loc (Evaluation.resume loc lines (rest xs))
      env (env.state w pending) (x,args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  have := Print.base (xs:=xs)
  cases value.result with
  | num held =>
    obtain ⟨j,rfl⟩ := splitGas gas 3
    obtain ⟨t,u,_,_,ready,_,eq⟩ := Expression.Pointer.call h.active
      (dst:=textpc%L.usingCommand_12) (textstep%L.usingCommand_8 _) j
    have no : ¬(s.get .X15 == 1) = true := by
      rw [held.width_eq]
      cases Spec.Value.kind _ <;> decide
    rw [ite_eq_right no] at ready
    rw [eq]
    exact ready.fail Control.Repair.correction .typeMismatch pending (by omega)
  | @str mask tag slot =>
    obtain ⟨j,rfl⟩ := splitGas gas 7
    obtain ⟨t,u,fr,last,ptr,size,k,eq⟩ := stringLength h (reg:=.X3) (dst:=textpc%L.usingCommand_12)
      (textstep%L.usingCommand_8 _) tag slot j
    rw [eq]
    exact checkMask (h.move fr last k) (slot.keep k) (value.slot mask rfl).2 ptr size (by omega)

theorem formatted : Formatted P := by
  intro w env shadow r loc lines stop n xs s m gas raw h trim pending enough
  rw [setup]
  apply Print.readItem h trim pending _ (dst:=textpc%L.usingCommand_8) (textstep%L.usingCommand_4 _) (by omega)
  intro e ys t u count d g used top result wide pay
  rw [←wide,←used.next]
  exact maskValue (Evaluation.focus top) result (by omega)

end GWBasic.Proofs.Text.Print.Using
