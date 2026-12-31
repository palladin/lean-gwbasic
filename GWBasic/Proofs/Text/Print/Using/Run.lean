import GWBasic.Proofs.Text.Print.Using.Window

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq located splitGas)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)
open ImageIndex (opcode)
open Entry.Flow (head)
open Statement (Fragment)
open High (HasByte)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k : Nat} {dst : Int64} {b : UInt8}
  {cs : List Char} {c : Char} {v : Spec.Value} {d : MachineData} {z : Nat} {a : CPU.State}
  {r : Fragment} {mask : String}

/-! The three mask scans all compare the current pointer with the end before reading a byte. A missing first hash is an error, while either digit run can end at the last byte. -/

section
inductive Scan
  | margin | whole | fraction

def Scan.startPC : Scan → Int64
  | .margin => textpc%L.maskPrefix
  | .whole => textpc%L.fieldHashes_4
  | .fraction => textpc%L.fractionalHashes_4

def Scan.endPC : Scan → Int64
  | .margin => textpc%L.illegal
  | _ => textpc%L.maskEnd

def Scan.next : Scan → Int64
  | .margin => textpc%L.maskPrefix_12
  | .whole => textpc%L.fieldHashes_16
  | .fraction => textpc%L.fractionalHashes_16

variable {kind : Scan}

private theorem cmp (kind : Scan) (s : CPU.State) :
    Block.atInstruction kind.startPC s =
      .ok (.internal,located (kind.startPC+4) (compared s .X5 (s.get .X3))) := by
  cases kind with
  | margin => have h := textstep%L.maskPrefix s;rw [BitVec.shiftLeft_zero] at h;exact h
  | whole => have h := textstep%L.fieldHashes_4 s;rw [BitVec.shiftLeft_zero] at h;exact h
  | fraction => have h := textstep%L.fractionalHashes_4 s;rw [BitVec.shiftLeft_zero] at h;exact h

private theorem je (kind : Scan) (s : CPU.State) :
    Block.atInstruction (kind.startPC+4) s =
      .ok (.internal,located (if s.equal then kind.endPC else kind.startPC+8) s) := by
  cases kind with
  | margin => exact textstep%L.maskPrefix_4 s
  | whole => exact textstep%L.fieldHashes_8 s
  | fraction => exact textstep%L.fractionalHashes_8 s

theorem check (kind : Scan) (h : At n kind.startPC s m) (win : Window s m.data cs) (gas : Nat) :
    ∃ t u, Frame s t [] ∧ At n (if cs = [] then kind.endPC else kind.startPC+8) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨b,hb,kb,eb⟩ := h.step (cmp kind s) (gas+1) (by cases kind <;> decide +kernel)
  obtain ⟨u,last,k,eq⟩ := hb.step (je kind _) gas (by cases kind <;> decide +kernel)
  simp only [win.test] at last
  exact ⟨_,u,Frame.refl.cmp,last,kb.trans k,eb.trans eq⟩

theorem fetch (kind : Scan) (h : At n kind.startPC s m) (win : Window s m.data (c::cs)) (gas : Nat) :
    ∃ t u, Frame s t [.X0] ∧ At n kind.next t u ∧ Window t u.data (c::cs) ∧
      (∀ b : UInt8, t.get .X0 = CPU.widen b ↔ c = Char.ofNat b.toNat) ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,b,fa,ha,kb,eb⟩ := check kind h win (gas+1)
  rw [ite_eq_right (by simp)] at ha
  have buf := win.keep h ha fa kb
  have read : HasByte b.data (CPU.val b.data .X5) c.toNat.toUInt8 := by
    rw [ha.rep.state.data.values];exact buf.buf.head
  have op : opcode (kind.startPC+8) = ⟨.W32,.LDRB XReg.X0 (Block.atReg .X5)⟩ := by cases kind <;> rfl
  obtain ⟨u,last,k,eq⟩ := ha.assign (r:=.X0) (v:=CPU.widen c.toNat.toUInt8) (dst:=kind.startPC+8+4)
    (by rw [op];exact Block.byteLoad _ .X5 read) gas (by decide)
    (by cases kind <;> decide +kernel) (by cases kind <;> decide +kernel) (by rw [op];exact nofun)
  rw [show kind.startPC+8+4 = kind.next by cases kind <;> rfl] at last
  have f : Frame s (a.put .X0 (CPU.widen c.toNat.toUInt8)) [.X0] := (fa.weaken (by decide)).put (by decide)
  refine ⟨_,u,f,last,win.keep h last f (kb.trans k),?_,kb.trans k,eb.trans eq⟩
  intro b
  rw [get_put,ite_eq_left rfl]
  exact byteEq (win.buf.bytes c (by simp))

end

/-! The literal scan either reaches the first hash or signals Illegal function call without reading past the end. -/

abbrev scanRegs : List XReg := [.X0,.X5]

theorem margin (h : At n textpc%L.maskPrefix s m) (win : Window s m.data cs) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t scanRegs ∧
      At n (if atField cs = [] then textpc%L.illegal else textpc%L.fieldStartMask) t u ∧
      Window t u.data (atField cs) ∧ t.get .X5 = s.get .X5 + .ofNat 64 (literal cs).length ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+(7*cs.length+2)) (.running none m) = Console.cycle .terminal g (.running none u) := by
  induction cs generalizing s m gas with
  | nil =>
    obtain ⟨t,u,fr,last,k,eq⟩ := check .margin h win gas
    rw [ite_eq_left rfl] at last
    exact ⟨gas,t,u,by omega,fr.weaken (by decide),last,win.keep h last fr k,
      by simp [literal,fr.reg .X5 (by decide)],k,eq⟩
  | cons c cs ih =>
    let j := gas+(7*cs.length+2)
    obtain ⟨a,b,fa,ha,wa,byte,kb,eb⟩ := fetch .margin h win (j+4)
    have test := steps% L.maskPrefix_12 .. L.maskPrefix_16 from a
    have hash : (compared a .X0 35).equal = true ↔ c = '#' := by
      rw [compared_eq,beq_iff_eq];exact byte 35
    rw [show gas+(7*(c::cs).length+2) = j+4+3 by simp [j];omega,eb]
    have ptr := fa.reg .X5 (by decide)
    by_cases yes : c = '#'
    · subst c
      rw [ite_eq_left (hash.mpr rfl)] at test
      obtain ⟨g,u,low,last,k,run⟩ := ha.walk test (j+2)
      have f : Frame a (compared a .X0 35) [] := Frame.refl.cmp
      exact ⟨g,_,u,by unfold j at low;omega,(fa.weaken (by decide)).trans (f.weaken (by decide)),
        last,wa.keep ha last f k,by simp [literal,ptr,get_compared],kb.trans k,run⟩
    rw [ite_eq_right (mt hash.mp yes)] at test
    let r := compared a .X0 35
    let t := r.put .X5 (r.get .X5+1)
    have path := test.add (steps% L.maskPrefix_20 .. L.maskPrefix_24 from r)
    have f : Frame a t scanRegs := Frame.refl.cmp.put (by decide)
    obtain ⟨g,d,low,hd,kd,ed⟩ := ha.walk path j
    have pos : t.get .X5 = a.get .X5+1 := by simp [t,r,get_put,get_compared]
    have next := wa.advance ha hd f kd pos
    obtain ⟨l,rfl⟩ := splitGas g (7*cs.length+2) (by unfold j at low;omega)
    obtain ⟨i,z,u,le,fz,last,result,endPtr,ku,eu⟩ := ih hd next l
    rw [show atField (c::cs) = atField cs by simp [atField,literalStep,yes]]
    refine ⟨i,z,u,by unfold j at low;omega,(fa.weaken (by decide)).trans (f.trans fz),last,result,?_,
      kb.trans (kd.trans ku),ed.trans eu⟩
    rw [endPtr,pos,ptr,literalStep,ite_eq_right yes,List.length_cons,BitVec.ofNat_add,
      BitVec.add_assoc,BitVec.add_comm (.ofNat 64 (literal cs).length)]
    rfl

/-! Only the hashes after the decimal point increment X7. The two scans share one induction over the unread mask. -/

inductive Part
  | integral | fractional

def Part.mode : Part → Scan
  | .integral => .whole
  | .fractional => .fraction

def Part.count : Part → Nat → Nat
  | .integral, _ => 0
  | .fractional, n => n

def Part.exit : Part → List Char → Int64
  | .integral, cs => if cs.head? == some '.' then textpc%L.fractionalHashes else textpc%L.maskEnd
  | .fractional, _ => textpc%L.maskEnd

abbrev countRegs : List XReg := [.X0,.X5,.X7]

def CodeOf (s : CPU.State) (c : Char) := ∀ b : UInt8, s.get .X0 = CPU.widen b ↔ c = Char.ofNat b.toNat

theorem hashPath (part : Part) (byte : CodeOf s '#') :
    ∃ t, Frame s t countRegs ∧ Path 5 part.mode.next s part.mode.startPC t ∧
      t.get .X5 = s.get .X5+1 ∧ t.get .X7 = s.get .X7+.ofNat 64 (part.count 1) := by
  have yes : (compared s .X0 35).equal = true := by
    rw [compared_eq,beq_iff_eq];exact (byte 35).mpr rfl
  let a := compared s .X0 35
  cases part with
  | integral =>
    have test := steps% L.fieldHashes_16 .. L.fieldHashes_20 from s
    rw [ite_eq_left yes] at test
    have path := test.add (Path.step (textstep%L.fieldHashes a))
    exact ⟨_,Frame.refl.cmp.put (by decide),path.extend (by decide),by simp [a,get_put,get_compared],
      by simp [a,get_put,get_compared,Part.count]⟩
  | fractional =>
    have test := steps% L.fractionalHashes_16 .. L.fractionalHashes_20 from s
    rw [ite_eq_right (by rw [yes];decide)] at test
    have path := test.add (steps% L.fractionalHashes_24 .. L.fractionalHashes_28 from a)
    let b := a.put .X7 (a.get .X7+1)
    have run := path.add (Path.step (textstep%L.fractionalHashes b))
    exact ⟨_,(Frame.refl.cmp.put (by decide)).put (by decide),run,
      by simp [b,a,get_put,get_compared],by simp [b,a,get_put,get_compared,Part.count]⟩

theorem endPath (part : Part) (byte : CodeOf s c) (no : c ≠ '#') (cs : List Char) :
    ∃ t, Frame s t [] ∧ Path 4 part.mode.next s (part.exit (c::cs)) t := by
  have ne : (compared s .X0 35).equal ≠ true := by
    change ¬ (compared s .X0 35).equal = true
    rw [compared_eq,beq_iff_eq];exact mt (byte 35).mp no
  let a := compared s .X0 35
  cases part with
  | integral =>
    have test := steps% L.fieldHashes_16 .. L.fieldHashes_20 from s
    rw [ite_eq_right ne] at test
    have path := test.add (steps% L.fieldHashes_24 .. L.fieldHashes_28 from a)
    have dot : (!(compared a .X0 46).equal) = true ↔ c ≠ '.' := by
      rw [Bool.not_eq_true',compared_eq,beq_eq_false_iff_ne,show a.get .X0 = s.get .X0 from rfl]
      exact not_congr (byte 46)
    simp only [dot,ite_not] at path
    simp only [Part.exit,List.head?_cons,beq_iff_eq,Option.some.injEq]
    exact ⟨_,Frame.refl.cmp.cmp,path⟩
  | fractional =>
    have test := steps% L.fractionalHashes_16 .. L.fractionalHashes_20 from s
    rw [ite_eq_left (by rw [Bool.not_eq_true'];exact Bool.eq_false_iff.mpr ne)] at test
    exact ⟨_,Frame.refl.cmp,test.extend (by decide)⟩

/-! The counters and pointer displacement after each run agree with takeWhile and drop, including empty runs. -/

theorem countHashes (part : Part) (h : At n part.mode.startPC s m) (win : Window s m.data cs) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t countRegs ∧ At n (part.exit (afterWhole cs)) t u ∧
      Window t u.data (afterWhole cs) ∧ t.get .X5 = s.get .X5+.ofNat 64 (hashes cs) ∧
      t.get .X7 = s.get .X7+.ofNat 64 (part.count (hashes cs)) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+(8*cs.length+2)) (.running none m) = Console.cycle .terminal g (.running none u) := by
  induction cs generalizing s m gas with
  | nil =>
    obtain ⟨t,u,fr,last,k,eq⟩ := check part.mode h win gas
    rw [ite_eq_left rfl,show part.mode.endPC = part.exit (afterWhole []) by cases part <;> rfl] at last
    refine ⟨gas,t,u,by omega,fr.weaken (by decide),last,win.keep h last fr k,?_,?_,k,eq⟩
    · simp [hashes,fr.reg .X5 (by decide)]
    · cases part <;> simp [Part.count,hashes,fr.reg .X7 (by decide)]
  | cons c cs ih =>
    let j := gas+(8*cs.length+2)
    obtain ⟨a,b,fa,ha,wa,byte,kb,eb⟩ := fetch part.mode h win (j+5)
    rw [show gas+(8*(c::cs).length+2) = j+5+3 by simp [j];omega,eb]
    have ptr := fa.reg .X5 (by decide)
    have cnt := fa.reg .X7 (by decide)
    by_cases eq : c = '#'
    · subst c
      obtain ⟨t,ft,path,pos,val⟩ := hashPath part byte
      obtain ⟨g,d,low,hd,kd,ed⟩ := ha.walk path j
      have next := wa.advance ha hd ft kd pos
      obtain ⟨l,rfl⟩ := splitGas g (8*cs.length+2) (by unfold j at low;omega)
      obtain ⟨i,z,u,le,fz,last,result,endPtr,endCnt,ku,eu⟩ := ih hd next l
      rw [nextHash,hashCount,ite_eq_left rfl]
      refine ⟨i,z,u,by unfold j at low;omega,(fa.weaken (by decide)).trans (ft.trans fz),last,result,?_,?_,
        kb.trans (kd.trans ku),ed.trans eu⟩
      · rw [endPtr,pos,ptr,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_comm (.ofNat 64 (hashes cs))];rfl
      rw [endCnt,val,cnt]
      cases part with
      | integral => simp [Part.count]
      | fractional =>
        simp only [Part.count,BitVec.ofNat_add,BitVec.add_assoc]
        rw [BitVec.add_comm (.ofNat 64 1)]
    obtain ⟨t,ft,path⟩ := endPath part byte eq cs
    obtain ⟨g,u,low,last,k,run⟩ := ha.walk path (j+1)
    rw [show afterWhole (c::cs) = c::cs by simp [afterWhole,hashCount,eq],hashCount,ite_eq_right eq]
    refine ⟨g,t,u,by unfold j at low;omega,(fa.weaken (by decide)).trans (ft.weaken (by decide)),
      last,wa.keep ha last ft k,?_,?_,kb.trans k,run⟩
    · simp [ft.reg .X5 (by decide),ptr]
    cases part <;> simp [Part.count,ft.reg .X7 (by decide),cnt]

end GWBasic.Proofs.Text.Print.Using
