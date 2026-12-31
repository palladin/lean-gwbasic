import GWBasic.Proofs.Text.Expression.Binary.Power.SitesConvert
import GWBasic.Proofs.Text.Expression.Binary.Power.Real

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Core AArch64 Interactive
open Control (Correction)
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineData MachineState)
open Control.Path (exec)
open Temps (At)
open Spec (Datum Code Value Evaluation)
open Spec.Session (perform)
open Spec.MBF (magnitude Magnitude)
open Calls (Space)
open Spec.Power
open Interactive.Entry.Packed (Holds)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended.Arithmetic (regs)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {b : UInt8} {x y : Value} {w shadow : Spec.Workspace} {env : Runtime}
  {loc : Option Nat} {lines : List Spec.Line} {last : Nat} {st : Stack} {r : Statement.Fragment}
  {xs : Code} {pending : Spec.Pending} {P : Invariant} {k : Action.Done Datum} {p bits : Nat}
  {base : Spec.Power.Binary} {neg : Bool} {v : Magnitude}

/-! The saved sign of a floating exponent agrees with the sign after narrowing, including zero and saturation. -/

section
open Interactive.Entry.Packed (storable_unpack)
open Interactive.Entry.Conversion (cut single_pack sign_zero)

theorem polarity (flt : y.kind ≠ .integer) (coerced : outcome (y.coerceTo .single) = some x) :
    x.negative = y.negative := by
  cases y with
  | integer => exact False.elim (flt rfl)
  | single f =>
    change some (Value.single f) = some x at coerced
    cases coerced
    rfl
  | double f =>
    let z := cut (Spec.MBF.unpack .double f.bits.toNat)
    let w := z.rounded .single true
    let neg := (Value.double f).negative
    have eq : (Value.double f).convert .single =
        if w.e > 255 then none else some (Spec.MBF.pack .single neg w) := rfl
    rw [Value.coerceTo,eq] at coerced
    by_cases bound : w.e > 255
    · rw [ite_eq_left bound] at coerced
      change some (Spec.MBF.largest .single neg) = some x at coerced
      cases coerced
      change (Spec.MBF.largest .single neg).negative = neg
      cases neg <;> rfl
    rw [ite_eq_right bound] at coerced
    change some (Spec.MBF.pack .single neg w) = some x at coerced
    cases coerced
    change (Spec.MBF.pack .single neg w).negative = neg
    rcases storable_unpack .double f.bits.toNat f.bits.toNat_lt with zero | ⟨norm,lo,hi⟩
    · have off : neg = false := sign_zero (by rw [zero])
      have zz : w = ⟨0,0⟩ := by unfold w z;rw [zero];rfl
      rw [zz,off];rfl
    have ok : Entry.Packed.Normal .single z.m := by
      change Entry.Packed.Normal .single ((Spec.MBF.unpack .double f.bits.toNat).m / 2^32)
      simp [Entry.Packed.Normal,Spec.MBF.Precision.width] at norm ⊢
      omega
    obtain ⟨good,pos,_⟩ := Entry.Packed.Rounding.rounded_normal (x := z) ok true
    have up : w.e ≤ 255 := by omega
    have positive : 0 < w.e := Int.lt_of_lt_of_le lo pos
    have align : w.m % 256 = 0 := by
      unfold w
      rw [Entry.Packed.Rounding.rounded_spec]
      cases Entry.Packed.Rounding.up true z.m <;> simp [Entry.Packed.Normal,Spec.MBF.Precision.width] at ok ⊢ <;> split <;> simp <;> omega
    exact (single_pack (x := w) good positive up align neg).1

end

/-! Keep conversion output in the observable trace, once per operand and in evaluation order. -/

section
open Interactive.Entry.Scan.Extended.Conversion (Site)
open Interactive.Entry.Scan.Extended.Conversion renaming callRegs → convScratch

inductive Rounded (source value : Value) : List UInt8 → Prop where
  | normal (ok : source.coerceTo .single = .ok value) : Rounded source value []
  | overflow (warn : source.coerceTo .single = .overflow (.ok value)) :
      Rounded source value "Overflow\r\n".toUTF8.data.toList

variable {bs : List UInt8}

theorem Rounded.value (h : Rounded x y bs) : outcome (x.coerceTo .single) = some y := by
  cases h with
  | normal ok => rw [ok];rfl
  | overflow warn => rw [warn];rfl

theorem Rounded.kind (h : Rounded x y bs) : y.kind = .single := coerced_kind h.value

def margin (env : Runtime) (bs : List UInt8) : Nat := if bs.isEmpty then env.column else 0

theorem marginBound (env : Runtime) (bs : List UInt8) : margin env bs ≤ 80 := by
  unfold margin
  split
  · exact env.bound
  · decide

abbrev adjusted (env : Runtime) (bs : List UInt8) :=
  env.move (margin env bs) (marginBound env bs)

theorem Rounded.result (h : Rounded x y bs) (next : Value → Evaluation Value)
    (env : Runtime) (w : Spec.Workspace) (pending : Spec.Pending) (loc : Option Nat)
    (k : Action.Done Datum) :
    perform .terminal (env.state w pending) loc env (evaluated ((x.coerceTo .single).bind next)) k =
      output bs (perform .terminal ((adjusted env bs).state w pending) loc env (evaluated (next y)) k) := by
  cases h with
  | normal ok => rw [ok];rfl
  | overflow warn =>
    rw [warn,Evaluation.bind,Evaluation.bind,evaluated,Spec.Action.liftEval,Action.bind,Action.bind,Action.write,Action.bind,Action.setColumn,evaluated,Action.bind]
    rfl

private theorem emptyOutput {α : Type} {k l : Cycle α} (eq : k = l) : k = output [] l := by
  rw [eq];rfl

theorem convert (h : At n pc s m) (val : Holds s x) (width : s.get .X8 = 4) (column : s.get .X13 = .ofNat 64 env.column)
    (site : Site pc dst) (gas : Nat) (cut : region.cut dst = true := by decide +kernel) :
    ∃ g t u y bs, gas ≤ g ∧ Frame s t (.X13 :: convScratch) ∧ At n dst t u ∧ CPU.PreservesUpper m.data u.data ∧
      Holds t y ∧ Rounded x y bs ∧ t.get .X13 = .ofNat 64 (margin env bs) ∧
      Console.cycle .terminal (gas+403) (.running none m) =
        output bs (Console.cycle .terminal g (.running none u)) := by
  obtain ⟨g,t,le,out⟩ := site.run val (kind := .single) width gas
  generalize gas + 403 = start at out ⊢
  generalize eq : x.coerceTo .single = v at out
  cases out with
  | ok fr held path =>
    obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region := region) h.rep (path.trans (Block.exit cut g t))
    refine ⟨g,t,u,_,[],le,fr.weaken (by decide),⟨rep,h.area.upper kept⟩,kept,held,.normal eq,
      (fr.reg _ (by decide)).trans column,?_⟩
    exact emptyOutput same
  | error =>
    unfold Value.coerceTo at eq
    split at eq <;> contradiction
  | warning fr col held path =>
    unfold Spec.emit Entry.Scan.Extended.exec at path
    rw [Block.exit cut g t] at path
    obtain ⟨u,rep,kept,_,same⟩ := Block.emits (region := region) h.rep path
    exact ⟨_,_,_,_,_,le,fr,⟨rep,h.area.upper kept⟩,kept,held,.overflow eq,col,same⟩

end

/-! Save the converted base and both signs in the new frame. Move the original exponent into the primary operand registers. -/

section
open Interactive.Entry.Arithmetic (Other)

theorem prepareExponent (other : Other s y) :
    ∃ t, Frame s t [.X17,.X14,.X15,.X23,.X8] ∧ Holds t y ∧ t.get .X8 = 4 ∧
      Path 5 textpc%L.powerSave_12 s textpc%L.powerSave_32 t := by
  have p := steps% L.powerSave_12 .. L.powerSave_28 from s
  refine ⟨_,?_,⟨?_,?_⟩,?_,p⟩
  · keep_registers
  · simp [get_put,other.sign]
  · have code := other.code
    have mag := other.man
    have expo := other.expo
    cases y with
    | integer z => exact ⟨by simp [get_put,code];rfl,by simp [get_put];exact mag⟩
    | single z | double z =>
      exact ⟨by simp [get_put,code];rfl,by simp [get_put];exact expo (by intro h;cases h),by simp [get_put];exact mag⟩
  · simp [get_put]

theorem save (h : At n textpc%L.powerSave s m) (sp : Space m.data (p+32))
    (lo : 196608 ≤ p) (single : x.kind = .single) (val : Holds s x)
    (other : Other s y) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [.X17,.X14,.X15,.X23,.X8] ∧ At n textpc%L.powerSave_32 t u ∧
      Space u.data p ∧ Calls.Preserved (p+32) m.data u.data ∧ FrameData u.data p x y.negative ∧
      Holds t y ∧ t.get .X8 = 4 ∧ Console.cycle .terminal (gas+8) (.running none m) =
        Console.cycle .terminal g (.running none u) := by
  have hi := sp.upper
  have sub := Calls.sub (off := 32) sp (by omega) textpc%L.powerSave
  rw [Nat.add_sub_cancel] at sub
  obtain ⟨b,hb,sb,kb,_,eb⟩ := Calls.adjust (cap := p+32) h sp lo (by omega)
    (by have := sp.aligned;omega) sub (gas+7)
  obtain ⟨c,hc,sc,kc,l,r,_,ec⟩ := Calls.store hb sb .X17 .X14 0 (cap := p+32) (by omega) hi (gas+6)
  obtain ⟨d,hd,sd,kd,sign,flag,retain,ed⟩ := Calls.store hc sc .X23 .X3 16 (cap := p+32) (by omega) hi (gas+5)
  obtain ⟨num,_⟩ := Entry.Scan.Extended.Arithmetic.number (p := .single) val single
  have mant : s.get .X17 = BitVec.ofNat 64 (magnitude x).m := by
    rw [←num.mantissa,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [mant] at l
  rw [num.exponent] at r
  rw [val.1] at sign
  rw [other.sign] at flag
  have data : FrameData d.data p x y.negative :=
    ⟨retain _ _ (by omega) (by omega) l,retain _ _ (by omega) (by omega) r,sign,flag⟩
  obtain ⟨t,fr,held,width,path⟩ := prepareExponent other
  obtain ⟨g,u,le,hu,ku,eu⟩ := hd.walk path gas
  exact ⟨_,_,_,le,fr,hu,sd.keep ku,((kb.trans kc).trans kd).trans (.upper ku),data.keep lo hi ku,
    held,width,eb.trans (ec.trans (ed.trans eu))⟩

end

/-! Correctness of the entire noninteger exponent path, including independent conversion warnings for both operands. -/

open Interactive.Entry.Arithmetic (Other)
open Interactive.Entry.Scan.Extended.Conversion (baseSite exponentSite)

theorem exponent (repair : Correction P) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.powerSave s m)
    (single : x.kind = .single) (val : Holds s x) (rhs : Other s y) (flt : y.kind ≠ .integer)
    (enough : budget st xs + 25064 ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (evaluated ((y.coerceTo .single).bind (real x))) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨i,rfl⟩ := splitGas gas 8
  let p := st.sp - 32
  have depth := h.depth
  have old : p+32 = st.sp := by unfold p;omega
  have lo : 196608 ≤ p := by omega
  have ready : Space m.data (p+32) := by rw [old];exact Space.live h
  have hi := ready.upper
  obtain ⟨g,t,u,le,ft,atU,sp,mem,saved,held,width,first⟩ := save h.machine
    ready lo single val rhs i
  obtain ⟨j,rfl⟩ := splitGas g 403
  obtain ⟨g',v,b,y',bs,le',fv,atB,upper,held',cv,col,second⟩ :=
    convert atU held width ((ft.reg _ (by decide)).trans h.active.column) exponentSite j
  have inv := polarity flt cv.value
  rw [←inv] at saved
  obtain ⟨_,l,ep,z,a,bound,fz,last,sp',mem',exit,eq⟩ :=
    realRun atB (sp.keep upper) hi (saved.keep lo hi upper)
      single cv.kind held' (need := budget st xs + 65) (gas := g') (by omega)
  have f : Frame s z (.X13 :: regs) := ((ft.weaken (by decide)).trans
    (fv.weaken (by decide))).trans (fz.weaken (by decide))
  have preserved := (mem.trans (.upper upper)).trans mem'
  rw [old] at sp' preserved
  have top := Calls.recoverAt h f last sp' preserved (margin env bs) (marginBound env bs)
    ((fz.reg _ (by decide)).trans col)
  rw [cv.result,first,second,eq]
  exact Entry.output_match _ (deliver repair pending k top exit bound cont)

theorem floating (repair : Correction P) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.realPower s m)
    (val : Holds s x) (rhs : Other s y) (flt : y.kind ≠ .integer) (width : s.get .X8 = 4)
    (enough : budget st xs + 25467 ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (evaluated (eval x y)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  have src : eval x y = (x.coerceTo .single).bind (fun a => (y.coerceTo .single).bind (real a)) := by
    cases y with
    | integer => exact False.elim (flt rfl)
    | single | double => rfl
  obtain ⟨i,rfl⟩ := splitGas gas 403
  obtain ⟨g,t,u,x',bs,le,fr,after,upper,held,cv,col,eq⟩ :=
    convert h.machine val width h.active.column baseSite i
  rw [src,cv.result,eq]
  exact Entry.output_match _ (exponent repair pending k (h.update fr after upper _ (marginBound env bs) col) cv.kind held
    (rhs.frame fr) flt (by omega) cont)

end GWBasic.Proofs.Text.Expression.Binary.Power
