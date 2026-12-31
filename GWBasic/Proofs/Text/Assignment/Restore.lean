import GWBasic.Proofs.Text.Assignment.Commit
import GWBasic.Proofs.Interactive.Assignment.Write
import GWBasic.Proofs.Text.Assignment.Loop
import GWBasic.Proofs.Text.Expression.Slot
import GWBasic.Proofs.Text.Expression.Binary.Types
import GWBasic.Proofs.Text.Evaluation.Atom

namespace GWBasic.Proofs.Text.Assignment

open Expression
open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Interactive.Entry.Flow (packed size)
open Statement (Fragment)
open Spec (Code Datum Symbol NumericType Value)
open Interactive.Entry.Packed (Holds)
open Temps (At)
open Spec.Session (perform)
open Control.Reference (keep)
open Evaluation
open Expression.Symbols
open Entry.Flow.Assignment (regs)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs : Code} {P : Invariant} {last : Nat} {a n : Nat} {c : Char} {v : Datum}
  {pending : Spec.Pending} {k : Success} {b : UInt8} {rs : List XReg} {sym : Symbol} {ix : List Nat}
  {j pos : Nat} {ty : NumericType} {value : Value} {x : String} {done : Action.Done Spec.Workspace}

/-! Write the converted numeric value through the packed-value subroutine and resume the BASIC statement. -/

section
open Entry.Packed renaming bytes → byteCount

verify_text L.storePacked .. L.storePacked_8

theorem number (h : Focus w env shadow r loc lines last n xs textpc%L.storePacked s m)
    (place : Place env sym ix pos) (endAt : args xs = []) (typed : Typed sym (.num value))
    (held : Holds s value) (addr : s.get .X2 = .ofNat 64 pos) (enough : 1400083 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (put w sym ix (.num value)) (continueAt loc lines (rest xs))) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 83
  obtain ⟨m₁,h₁,k₁,e₁⟩ := h.machine.step (textstep%L.storePacked s) (g+82)
  let a := s.put .X19 (s.get .X2)
  obtain ⟨m₂,h₂,k₂,e₂⟩ := h₁.step (textstep%L.storePacked_4 a) (g+81)
  let b := a.put .X30 (textpc%L.storePacked_8).toUInt64.toBitVec
  have fr : Frame s b regs := (Frame.refl.put (by decide)).put (by decide)
  have size := typed.length
  rw [payload,Entry.Packed.size,storageValue_kind] at size
  have boundary := place.bound h.active.saved
  have le : pos+byteCount value.kind ≤ 65536 := by omega
  have val : Holds b value := by
    exact held.frame (rs:=[.X19,.X30]) ((Frame.refl.put (by decide)).put (by decide))
  have ptr : b.get .X19 = .ofNat 64 pos := by simp [b,a,get_put,addr]
  obtain ⟨l,t,low,wr,_,path⟩ := Entry.Scan.Extended.Packed.writeValue val ptr le (g+1)
  have ret : CPU.returnPC b .X30 = textpc%L.storePacked_8 := by unfold CPU.returnPC;simp [b,get_put];try rfl
  rw [ret] at path
  obtain ⟨u,last,k,eq⟩ := scanned h₂ path
  obtain ⟨j,rfl⟩ := splitGas l 1
  obtain ⟨z,final,k₃,e₃⟩ := last.step (textstep%L.storePacked_8 t) j
  rw [e₁,e₂,eq,e₃]
  exact commit h place endAt typed ((wr.weaken (by decide : Entry.Packed.clobbered ⊆ regs)).before fr)
    final (k₁.trans (k₂.trans (k.trans k₃))) (by omega)

end

/-! Assignment converts to the destination type. Integer overflow aborts and a single-precision warning resumes with the saturated value. -/

section
open Entry.Scan.Extended (region exec)
open Entry.Scan.Extended.Conversion (storeSite)
open Entry.Packed (width)

theorem coerce (kind : sym.kind = some ty) (st : Spec.State) :
    perform .terminal st loc env (Spec.Action.store w sym ix (.num value)) done =
      perform .terminal st loc env (Spec.Action.liftEval (value.coerceTo ty))
        (fun e t x => perform .terminal t loc e (put w sym ix (.num x)) done) := by
  rw [storeEq,Action.bind,Symbol.coerce,kind]
  simp only [Datum.number,Action.bind,Action.pure]

theorem convert (h : Focus w env shadow r loc lines last n xs textpc%L.assignConvert s m)
    (place : Place env sym ix pos) (endAt : args xs = []) (kind : sym.kind = some ty)
    (held : Holds s value) (addr : s.get .X2 = .ofNat 64 pos) (target : s.get .X8 = width ty)
    (enough : 2000403 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Action.store w sym ix (.num value)) (continueAt loc lines (rest xs)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 403
  obtain ⟨l,t,lo,out⟩ := storeSite.run held target g
  rw [coerce kind]
  generalize cv : value.coerceTo ty = result at out ⊢
  cases out with
  | ok fr val path =>
    obtain ⟨u,last,k,eq⟩ := scanned h.machine path
    rw [eq]
    exact number (h.move fr last k) place endAt (.number (input:=value) kind (by rw [cv];rfl))
      val ((fr.reg _ (by decide)).trans addr) (by omega)
  | error fr path =>
    obtain ⟨u,last,k,eq⟩ := scanned h.machine path
    rw [eq]
    exact (h.move fr last k).active.fail Control.Repair.correction .overflow pending (by omega)
  | warning fr column val path =>
    have final : region.cut textpc%L.storePacked = true := by decide +kernel
    unfold Spec.emit exec at path
    rw [Block.exit final l t] at path
    obtain ⟨u,rep,kept,_,same⟩ := Block.emits (region:=region) h.machine.rep path
    have after : At n textpc%L.storePacked t u := ⟨rep,h.machine.area.upper kept⟩
    rw [same,Spec.Action.liftEval,Action.bind,Action.write]
    exact Entry.output_match _ (number (h.update fr after kept 0 (Nat.zero_le _) column) place endAt
      (.number (input:=value) kind (by rw [cv];rfl)) val ((fr.reg _ (by decide)).trans addr) (by omega))

end

/-! The string store maps the temporary slot to a pointer and copies exactly the stated byte count. -/

verify_text L.storeString_8 .. L.storeString_12

theorem string (h : Focus w env shadow r loc lines last n xs textpc%L.storeString_8 s m)
    (place : Place env sym ix pos) (endAt : args xs = []) (kind : sym.kind = none)
    (tag : s.get .X15 = 1) (slot : StringAt m.data (s.get .X17) x)
    (addr : s.get .X2 = .ofNat 64 pos) (enough : 1401286 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Action.store w sym ix (.str x)) (continueAt loc lines (rest xs)))
      (Console.cycle .terminal gas (.running none m)) := by
  have short := slot.short
  obtain ⟨g,rfl⟩ := splitGas gas (5*x.length+11)
  obtain ⟨a,u,link,lr,start,ka,ea⟩ := Pointer.call h.active (dst:=textpc%L.storeString_12)
    (textstep%L.storeString_8 s) (g+5*x.length+8)
  rw [tag,ite_eq_left (by decide)] at start
  obtain ⟨b,z,fr,last,ptr,kb,eb⟩ := Pointer.compute start lr (g+5*x.length+5)
  rw [link.reg _ (by decide)] at ptr
  have fab : Frame s b regs := (link.weaken (by decide)).trans (fr.weaken (by decide))
  have before : At n textpc%L.storeString_12 b z :=
    ⟨last.here.rep,h.machine.area.upper (ka.trans kb)⟩
  obtain ⟨c,hc,kc,ec⟩ := before.step (textstep%L.storeString_12 b) (g+5*x.length+4)
  let q := b.put .X19 (b.get .X25 + (b.get .X2 <<< 0))
  have fq : Frame b q [.X19] := Frame.refl.put (by decide)
  have dst : q.get .X19 = .ofNat 64 pos := by
    rw [get_put,ite_eq_left rfl,show b.get .X25 = 0#64 from before.rep.safe.base,BitVec.zero_add,BitVec.shiftLeft_zero,
      fab.reg _ (by decide),addr]
  have k := ka.trans (kb.trans kc)
  have read : Mem.loadBytes c.data.dmem (CPU.val c.data .X17) 1 = some [x.length.toUInt8] := by
    rw [hc.rep.state.data.values]
    change Mem.loadBytes _ (q.get .X17) 1 = _
    rw [fq.reg _ (by decide),ptr]
    exact (slot.keep k).length
  obtain ⟨d,hd,kd,ed⟩ := hc.assign (r:=.X20) (v:=CPU.widen x.length.toUInt8)
    (dst:=textpc%L.copyText) (Block.byteLoad _ .X17 read) (g+5*x.length+3)
  let p := q.put .X20 (CPU.widen x.length.toUInt8)
  have fp : Frame q p [.X20] := Frame.refl.put (by decide)
  have bound := (place.bound h.active.saved).2.1
  rw [Symbol.size,kind] at bound
  have idx : p.get .X20 = .ofNat 64 x.length := by
    rw [get_put,ite_eq_left rfl,Entry.Packed.widen_nat,show x.length.toUInt8.toNat = x.length from Nat.mod_eq_of_lt short]
  obtain ⟨t,e,wr,he,ke,ee⟩ := loop (pos:=pos) hd (slot.keep (k.trans kd)) (j:=x.length)
    (by rw [dataSize];omega) (by omega)
    ((fp.reg _ (by decide)).trans ((fq.reg _ (by decide)).trans ptr)) ((fp.reg _ (by decide)).trans dst) idx g
  rw [List.take_of_length_le (by rw [dataSize];omega)] at wr
  rw [show g+(5*x.length+11)=g+5*x.length+8+3 by omega,ea,eb,ec,ed,ee,storeEq,Action.bind,Symbol.coerce,kind]
  exact commit h place endAt (.text kind (by omega : x.length ≤ 255) slot.bytes)
    (wr.before (fab.trans ((fq.weaken (by decide)).trans (fp.weaken (by decide)))))
    he (k.trans (kd.trans ke)) (by omega)

/-! The two type-tag checks precede conversion or string copying. Mixed assignments report a type mismatch. -/

section
open Entry (compared)

verify_text L.writeName .. L.writeName_16
verify_text L.storeString .. L.storeString_4

def storePC (kind : Option NumericType) (v : Datum) : Int64 :=
  if kind.isNone then
    if !Binary.isString v then textpc%L.typeMismatch else textpc%L.storeString_8
  else
    if Binary.isString v then textpc%L.typeMismatch else textpc%L.assignConvert

theorem route (val : Expression.Returned s d v) (width : s.get .X8 = tag sym.kind) :
    ∃ t, Frame s t [] ∧ Path 5 textpc%L.writeName s (storePC sym.kind v) t := by
  let c := compared s .X8 1
  let t := compared c .X15 1
  have x : c.equal = sym.kind.isNone := by
    change (s.get .X8 == 1) = _
    rw [width]
    cases sym.kind with
    | none => rfl
    | some k => cases k <;> rfl
  have y : t.equal = Binary.isString v := Binary.leftTag (s:=s) val
  have first := (Path.step (textstep%L.writeName s)).add
    (Path.step (textstep%L.writeName_4 c))
  refine ⟨t,Frame.refl.cmp.cmp,?_⟩
  rw [x] at first
  rw [storePC]
  split
  · rename_i string
    rw [ite_eq_left string] at first
    have path := (first.add (Path.step (textstep%L.storeString c))).add (Path.step (textstep%L.storeString_4 t))
    rw [y] at path
    exact path.extend (by decide)
  · rename_i num
    rw [ite_eq_right num] at first
    have path := (first.add (Path.step (textstep%L.writeName_8 c))).add (Path.step (textstep%L.writeName_12 t))
    rw [y] at path
    split
    · rename_i isStr
      rw [ite_eq_left isStr] at path
      exact path.extend (by decide)
    · rename_i isNum
      rw [ite_eq_right isNum] at path
      exact path.add (Path.step (textstep%L.writeName_16 t))

theorem store (h : Focus w env shadow r loc lines last n xs textpc%L.writeName s m)
    (place : Place env sym ix pos) (endAt : args xs = []) (val : Expression.Returned s m.data v)
    (addr : s.get .X2 = .ofNat 64 pos) (width : s.get .X8 = tag sym.kind) (enough : 2000408 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Action.store w sym ix v) (continueAt loc lines (rest xs)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 5
  obtain ⟨t,fr,path⟩ := route val width
  obtain ⟨l,u,lo,last,kept,eq⟩ := h.machine.walk path g
  rw [eq]
  have next := h.move fr last kept
  have ptr := (fr.reg .X2 (by decide)).trans addr
  have wtag := (fr.reg .X8 (by decide)).trans width
  cases kind : sym.kind with
  | none =>
    rw [kind] at next
    cases val.keep fr kept with
    | str tag slot => exact string next place endAt kind tag slot ptr (by omega)
    | num held =>
      rw [storeEq,Action.bind,Symbol.coerce,kind]
      exact next.active.fail Control.Repair.correction .typeMismatch pending (by omega)
  | some k =>
    rw [kind] at next wtag
    cases val.keep fr kept with
    | num held => exact convert next place endAt kind held ptr wtag (by omega)
    | str tag slot =>
      rw [storeEq,Action.bind,Symbol.coerce,kind]
      exact next.active.fail Control.Repair.correction .typeMismatch pending (by omega)

end

/-! Reload the saved address and type after arbitrary right-hand-side effects and any newly allocated names. -/

open Calls (frame Space)
open ImageIndex (opcode)

variable {prior : Spec.Environment} {before : CPU.State} {prev : MachineData}

def slots (pos : Nat) (sym : Symbol) : List (Nat × Word) :=
  [(262128,.ofNat 64 pos),(262136,tag sym.kind)]

abbrev savedTarget (pos : Nat) (sym : Symbol) (env : Spec.Environment) (s : CPU.State) (d : MachineData) :=
  frame (outer env s d) 262128 (slots pos sym) 0

theorem restore (h : Top w env shadow r loc lines last textpc%L.storeNamed_32
    (savedTarget pos sym prior before prev) n xs textpc%L.storeNamed_32 s m)
    (place : Place prior sym ix pos) (val : ValueAt 0 n s m.data v) (gas : Nat) :
    ∃ t u, Focus w env shadow r loc lines last n xs textpc%L.storeNamed_40 t u ∧
      Place env sym ix pos ∧ Expression.Returned t u.data v ∧
      t.get .X2 = .ofNat 64 pos ∧ t.get .X8 = tag sym.kind ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have sp : Space m.data 262128 := Space.live h
  have addr := (Calls.saved h 262128 (.ofNat 64 pos) (by simp [slots])).2.2
  have ty := (Calls.saved h 262136 (tag sym.kind) (by simp [slots])).2.2
  obtain ⟨a,ha,ka,ea⟩ := Calls.two h.machine sp .X2 .X8 0 addr ty (gas+1)
  have op : opcode (textpc%L.storeNamed_32 + 4) = Calls.pop 16 := rfl
  obtain ⟨u,last,space,ku,_,eu⟩ := Calls.adjust (cap:=262144) (q:=262144) ha (sp.keep ka)
    (by decide) (by decide) (by decide) (by rw [op];exact Calls.add (sp.keep ka) 16 _) gas
  let t := (s.put .X2 (.ofNat 64 pos)).put .X8 (tag sym.kind)
  have fr : Frame s t [.X2,.X8] := (Frame.refl.put (by decide)).put (by decide)
  have k : Calls.Preserved 262144 m.data u.data := (Calls.Preserved.upper ka).trans ku
  have growth : Growth prior env := (h.saved.history prior prev rfl).1
  exact ⟨t,u,⟨h.ok,h.input,h.source.keep fr,k.active h.active fr last space,keep h.cursor fr,last.area.count,
    h.capacity⟩,place.grow growth,(k.valueAt val fr).result,by simp [t,get_put],by simp [t,get_put],ea.trans eu⟩

end GWBasic.Proofs.Text.Assignment
