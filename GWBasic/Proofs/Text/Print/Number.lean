import GWBasic.Proofs.Text.Print.Measure

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq splitGas encoded)

/-! The device_integer hook serves the file interpreter. Its terminal specialization is a silent return, whether or not a numeric item occupies the entire line. -/

section
open Control.Path (exec more)
open Spec (Value)
open Entry (Scratch)
open Entry.Scan.Extended hiding exec more
open Entry.Packed (Holds)
open Expression (Path)

variable {s t : CPU.State} {b : UInt8} {p q : Word} {len : Nat} {steps : List Nat} {v : Value}

verify_text L.checkIntegerRow .. L.numberSpace_8
verify_text L.device_integer .. L.device_integer

private def rowCases : List Entry.Test.Case :=
  [⟨.eq,0,textpc%L.integerRow⟩,⟨.eq,39,textpc%L.integerRow⟩,⟨.ne,58,textpc%L.padding⟩]

private theorem rowTests : Entry.Test.Checks exec .X1 textpc%L.integerRow textpc%L.checkIntegerRow_16 rowCases := by
  text_chain L.checkIntegerRow_16 to L.integerRow

private theorem checkRow (s : CPU.State) :
    ∃ t, Path 12 textpc%L.checkIntegerRow s textpc%L.padding t ∧ Frame s t [.X30] := by
  let a := compared (compared s .X13 0) .X3 0
  have p := steps% L.checkIntegerRow .. L.checkIntegerRow_4 from s
  split at p
  · exact ⟨_,p.extend (by decide),Frame.refl.cmp⟩
  have q := steps% L.checkIntegerRow_8 .. L.checkIntegerRow_12 from (compared s .X13 0)
  split at q
  · exact ⟨_,(p.add q).extend (by decide),Frame.refl.cmp.cmp⟩
  obtain ⟨t,kept,run⟩ := Path.test rowTests a
  have fr : Frame s t [.X30] := Frame.refl.cmp.cmp.trans (kept.weaken (by decide))
  have choices : Entry.Test.select textpc%L.integerRow (a.get .X1) rowCases = textpc%L.padding ∨
      Entry.Test.select textpc%L.integerRow (a.get .X1) rowCases = textpc%L.integerRow := by
    simp only [Entry.Test.select,rowCases];repeat' first | split | simp
  rcases choices with eq | eq
  · rw [eq] at run
    exact ⟨t,((p.add q).add run).extend (by decide),fr⟩
  rw [eq] at run
  let b := t.put .X30 textpc%L.padding
  have link : CPU.returnPC b .X30 = textpc%L.padding := by simp [CPU.returnPC,b,get_put];rfl
  have last := Path.step (textstep%L.device_integer b)
  rw [link] at last
  exact ⟨b,(((p.add q).add run).add (.step (textstep%L.integerRow t))).add last,fr.put (by decide)⟩

theorem cells (v : Value) : v.text.length = v.magnitudeText.length + 2 := by
  rw [Value.text,String.length_append,String.length_append]
  have one : (if v.negative then "-" else " ").length = 1 := by split <;> rfl
  rw [one,show " ".length = 1 by rfl]
  omega

theorem prepare (val : Holds s v) :
    ∃ t, Path 2682 textpc%L.item_48 s textpc%L.padding_4 t ∧
      Scratch 65408 s t Format.saved ∧ Ready t v.magnitudeText ∧ t.get .X6 = .ofNat 64 v.text.length := by
  obtain ⟨a,step,fr,ready,len⟩ := measure val
  obtain ⟨b,run,fb⟩ := checkRow a
  let t := b.put .X6 (b.get .X6 + 2)
  have f : Frame a t [.X30,.X6] := (fb.weaken (by decide)).put (by decide)
  refine ⟨t,(step.add run).add (.step (textstep%L.padding _)),fr.trans (Scratch.frame f),ready.keep f,?_⟩
  simp [t,get_put,fb.reg .X6 (by decide),len,cells,BitVec.ofNat_add]

end

/-! The leading sign cell is a minus or a space. The final space advances the cursor to the reserved position. -/

section
open Entry.Extended.Diagnostic (Message exec more)
open Entry (get_compared)
open Entry.Scan.Extended hiding exec more Message
open Entry.Packed (signWord)

variable {s t : CPU.State} {b : UInt8} {k : Action.Done Unit}

private theorem writeSign (val : s.get .X0 = CPU.widen b) :
    ∃ t, exec 2 textpc%L.writeSign s = output [b] (exec 0 textpc%L.writeSign_4 t) ∧ Frame s t [.X0,.X30] := by
  let a := s.put .X30 textpc%L.writeSign_4
  have fr : Frame s a [.X30] := Frame.refl.put (by decide)
  have link : CPU.returnPC a .X30 = textpc%L.writeSign_4 := by simp [CPU.returnPC,a,get_put];rfl
  have ch : CPU.byte (a.get .X0) = b := by rw [fr.reg _ (by decide),val];simp [CPU.byte,CPU.widen]
  rw [more (textstep%L.writeSign _)]
  refine ⟨a,?_,fr.weaken (by decide)⟩
  unfold exec
  rw [Block.put _ _ (by decide +kernel),ch,link]
  rfl

theorem sign {neg : Bool} (val : s.get .X23 = signWord neg) :
    ∃ k t, k ≤ 6 ∧ exec k textpc%L.padding_8 s = output (encoded (if neg then "-" else " "))
      (exec 0 textpc%L.writeSign_4 t) ∧ Frame s t [.X0,.X30] := by
  let a := compared (s.put .X0 32) .X23 0
  have fr : Frame s a [.X0,.X30] := (Frame.refl.put (by decide)).cmp
  cases neg with
  | false =>
    obtain ⟨t,run,ft⟩ := writeSign (s:=a) (b:=32) (by simp [a,get_compared,get_put];rfl)
    refine ⟨5,t,by decide,?_,fr.trans ft⟩
    rw [more (textstep%L.padding_8 _),more (textstep%L.padding_12 _),more (textstep%L.padding_16 _),
      ite_eq_left (by simp [compared_eq,get_put,val,signWord])]
    exact run
  | true =>
    obtain ⟨t,run,ft⟩ := writeSign (s:=a.put .X0 45) (b:=45) (by simp [get_put];rfl)
    refine ⟨6,t,by decide,?_,(fr.put (by decide)).trans ft⟩
    rw [more (textstep%L.padding_8 _),more (textstep%L.padding_12 _),more (textstep%L.padding_16 _),
      ite_eq_right (by simp [compared_eq,get_put,val,signWord]),more (textstep%L.padding_20 _)]
    exact run

private theorem space : Message textpc%L.numberSpace textpc%L.numberSpace_8 [32] := by emit_text_bytes

theorem finalSpace (s : CPU.State) :
    ∃ t, exec 4 textpc%L.numberSpace s = output [32] (exec 0 textpc%L.itemEnd t) ∧ Frame s t [.X0,.X30] := by
  obtain ⟨t,fr,run⟩ := space s 1
  rw [more (textstep%L.numberSpace_8 _)] at run
  exact ⟨t,run,fr⟩

end

/-! Integers emit digits from the measured power. Floating-point values emit a previously formatted byte buffer. -/

section
open Entry.Extended.Diagnostic (Message exec more)
open Kraken.AArch64 (MachineState MachineData XReg)
open Expression.Temps (At)
open Entry.Scan.Extended hiding exec more Message

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {pc : Int64} {b : UInt8}
  {d e : MachineData} {q : Word} {c : Char} {x : String} {k : Action.Done Unit} {w : Spec.Workspace}

abbrev digitRegs : List XReg := [.X0,.X16,.X20,.X21,.X22,.X27,.X28,.X30]

theorem magnitude (h : At n textpc%L.writeSign_4 s m) (ready : Ready s x) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t digitRegs ∧ At n textpc%L.numberSpace t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+154) (.running none m) = output (encoded x) (Console.cycle .terminal g (.running none u)) := by
  let a := compared s .X15 2
  have fr : Frame s a [] := Frame.refl.cmp
  obtain ⟨c,hc,kc,ec⟩ := h.step (textstep%L.writeSign_4 _) (gas+153)
  obtain ⟨d,hd,kd,ed⟩ := hc.step (textstep%L.writeSign_8 a) (gas+152)
  cases ready with
  | @integer i k kind small w bound value power =>
    rw [ite_eq_left (by rw [compared_eq,kind];rfl)] at hd
    let b := a.put .X30 textpc%L.numberSpace
    have link : Frame s b [.X30] := (fr.weaken (by decide)).put (by decide)
    obtain ⟨t,run,ft⟩ := Entry.Display.Extended.digits 0 small w bound
      ((link.reg _ (by decide)).trans value) ((link.reg _ (by decide)).trans power)
    rw [show CPU.returnPC b .X30 = textpc%L.numberSpace by simp [CPU.returnPC,b,get_put];rfl] at run
    obtain ⟨e,he,ke,ee⟩ := hd.step (textstep%L.integerPart _) (gas+151)
    obtain ⟨g,fuel⟩ := splitGas (gas+151) (0+2+9*(k+1))
    obtain ⟨u,last,ku,eu⟩ := emitted he.rep run g
    refine ⟨g,t,u,by omega,(link.weaken (by decide)).trans (ft.weaken (by decide)),
      ⟨last,he.area.upper ku⟩,kc.trans (kd.trans (ke.trans ku)),?_⟩
    rw [ec,ed,ee,fuel,eu]
  | float kind out =>
    rw [ite_eq_right (by rw [compared_eq,beq_iff_eq];exact kind)] at hd
    let b := a.put .X30 textpc%L.writeSign_16
    have link : Frame s b [.X30] := (fr.weaken (by decide)).put (by decide)
    obtain ⟨e,he,ke,ee⟩ := hd.step (textstep%L.writeSign_12 _) (gas+151)
    have buf := out.frame link
    obtain ⟨g,t,lo,run,ft⟩ := Format.putMagnitude buf.endAt buf.bytes buf.nonempty buf.bound (gas+1)
    rw [show CPU.returnPC b .X30 = textpc%L.writeSign_16 by simp [CPU.returnPC,b,get_put];rfl] at run
    obtain ⟨j,rfl⟩ := splitGas g 1
    unfold segment Entry.Scan.Extended.exec at run
    rw [Block.exit (region:=Entry.Scan.Extended.region) (pc:=textpc%L.writeSign_16) (by decide +kernel)] at run
    obtain ⟨q,hq,kq,_,eq⟩ := Block.emits (region:=Entry.Scan.Extended.region) he.rep run
    have ok : At n textpc%L.writeSign_16 t q := ⟨hq,he.area.upper kq⟩
    obtain ⟨u,last,ku,eu⟩ := ok.step (textstep%L.writeSign_16 _) j
    refine ⟨j,t,u,by omega,(link.weaken (by decide)).trans (ft.weaken (by decide)),
      last,kc.trans (kd.trans (ke.trans (kq.trans ku))),?_⟩
    rw [ec,ed,ee,eq,eu]

end

/-! A numeric item reserves one sign cell, the magnitude and a trailing space. Integer, single and double values return to the same loop. -/

open Control.Path (exec more)
open Kraken.AArch64 (MachineState MachineData)
open Expression.Temps (At)
open Terminal (Width)
open Spec (Code Value)
open Statement (Fragment)
open Entry.Scan.Extended hiding exec more
open Entry.Packed (signWord)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {dst : Int64} {b : UInt8}
  {d : MachineData} {c : Char} {len : Nat} {loc : Option Nat} {k : Action.Done Unit}
  {w shadow : Spec.Workspace} {env : Runtime} {lines : List Spec.Line} {stop : Nat} {xs : Code}
  {r : Fragment} {v : Value}

theorem numberBody (h : At n textpc%L.padding_8 s m)
    (sg : s.get .X23 = signWord v.negative) (ready : Ready s v.magnitudeText) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t digitRegs ∧ At n textpc%L.itemEnd t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+164) (.running none m) = output (rendered v.text.toList)
        (Console.cycle .terminal g (.running none u)) := by
  obtain ⟨k,a,le,path,fr⟩ := sign sg
  obtain ⟨j,fuel⟩ := splitGas (gas+164) k
  obtain ⟨b,hb,kb,eb⟩ := emitted h.rep path j
  obtain ⟨l,rfl⟩ := splitGas j 154
  obtain ⟨i,c,d,lo,fc,hc,kd,ed⟩ := magnitude (n:=n) ⟨hb,h.area.upper kb⟩ (ready.keep fr) l
  obtain ⟨g,rfl⟩ := splitGas i 4
  obtain ⟨t,run,ft⟩ := finalSpace c
  obtain ⟨u,last,ku,eu⟩ := emitted hc.rep run g
  refine ⟨g,t,u,by omega,((fr.weaken (by decide)).trans fc).trans (ft.weaken (by decide)),
    ⟨last,hc.area.upper ku⟩,kb.trans (kd.trans ku),?_⟩
  rw [fuel,eb,ed,eu,textOutput ready,Value.text,Entry.encoded_append,Entry.encoded_append,
    outputAppend,outputAppend]
  rfl

theorem numbers : Numbers := by
  intro w env shadow r loc lines stop n xs s m v h val gas
  obtain ⟨a,path,fr,ready,len⟩ := prepare val
  obtain ⟨j,b,lo,hb,kb,eb⟩ := h.machine.walk path (gas+5521)
  have current := preserved h (fr.weaken (by decide) (by decide)) hb kb
  have cfg := Terminal.widthOf h.active.saved.persistent
  obtain ⟨i,rfl⟩ := splitGas j 28
  obtain ⟨l,c,d,le,fc,hc,atCol,kd,ed⟩ := beginItem hb (cfg.keep kb)
    current.active.column len env.bound (by rw [cells];have := ready.length;omega)
    (dst:=textpc%L.padding_8) (textstep%L.padding_4 _) i
  obtain ⟨k,rfl⟩ := splitGas l 164
  have sg := (fc.reg .X23 (by decide)).trans ((fr.reg _ (by decide)).trans val.1)
  obtain ⟨g,t,u,low,ft,last,ku,eu⟩ := numberBody (v:=v) hc sg (ready.keep fc) k
  have all : Frame a t (.X13 :: digitRegs) := (fc.weaken (by decide)).trans (ft.weaken (by decide))
  have final := current.update all last (kd.trans ku) _ (bounded (Width.range cfg) env.bound)
    ((ft.reg _ (by decide)).trans atCol)
  exact ⟨g,t,u,by omega,final,by rw [eb,ed,eu]⟩

end GWBasic.Proofs.Text.Print
