import GWBasic.Proofs.Text.Print.Draw
import GWBasic.Proofs.Text.Expression.Slot
import GWBasic.Proofs.Text.Expression.Path
import GWBasic.Proofs.Text.Operand
import GWBasic.Proofs.Text.Terminal.ReadWidth
import GWBasic.Proofs.Text.Action

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put splitGas encoded)
open Control.Path (exec more)
open Kraken.AArch64 (MachineState MachineData XReg)
open Expression.Temps (At)
open High (HasByte)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {pc dst : Int64} {b : UInt8}
  {d e : MachineData} {p : Word} {cs : List Char} {c : Char} {x : String}

/-! The same display loop reads temporary strings above 64 KiB and formatted numbers in the low workspace. -/

structure Buffer (d : MachineData) (p : Word) (cs : List Char) : Prop where
  bytes : ∀ c ∈ cs, c.toNat ≤ 255
  data : ∀ j (h : j < cs.length), (p + BitVec.ofNat 64 j).toNat < 262144 ∧
    HasByte d (p + .ofNat 64 j) cs[j].toNat.toUInt8

theorem Buffer.keep (h : Buffer d p cs) (a : CPU.DataRep s d) (z : CPU.DataRep t e)
    (mem : t.mem = s.mem) (upper : CPU.PreservesUpper d e) : Buffer e p cs := by
  refine ⟨h.bytes,?_⟩
  intro j hj
  obtain ⟨bound,byte⟩ := h.data j hj
  refine ⟨bound,?_⟩
  unfold HasByte at *
  by_cases lo : (p + BitVec.ofNat 64 j).toNat < 65536
  · rw [z.mem _ lo,mem,←a.mem _ lo]
    exact byte
  rw [upper.memory _ _ (by omega) (by omega)]
  exact byte

theorem Buffer.head (h : Buffer d p (c::cs)) : HasByte d p c.toNat.toUInt8 := by
  have read : HasByte d (p + BitVec.ofNat 64 0) c.toNat.toUInt8 := (h.data 0 (by simp)).2
  simpa using read

theorem Buffer.tail (h : Buffer d p (c::cs)) : Buffer d (p+1) cs := by
  refine ⟨fun a mem => h.bytes a (by simp [mem]),?_⟩
  intro j hj
  rw [BitVec.add_assoc,show 1 + BitVec.ofNat 64 j = .ofNat 64 (j+1) by rw [BitVec.ofNat_add,BitVec.add_comm];rfl]
  exact h.data (j+1) (by simpa using hj)

theorem buffer (slot : Expression.StringAt d p x) : Buffer d (Expression.address p + 1) x.toList := by
  refine ⟨slot.bytes,?_⟩
  intro j hj
  rw [BitVec.add_assoc,show 1 + BitVec.ofNat 64 j = .ofNat 64 (j+1) by rw [BitVec.ofNat_add,BitVec.add_comm];rfl]
  have atJ := slot.chars j (by simpa [Variables.chars] using hj)
  have := Expression.address_eq slot.slot
  have := slot.slot
  have := slot.short
  rw [String.length_toList] at hj
  refine ⟨by rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega,?_⟩
  simpa [Variables.chars] using atJ

def rendered (cs : List Char) := encoded (String.ofList (cs.map displayChar))

theorem render_cons (small : c.toNat ≤ 255) :
    rendered (c::cs) = glyph c.toNat.toUInt8.toNat ++ rendered cs := by
  have code : c.toNat.toUInt8.toNat = c.toNat := Nat.mod_eq_of_lt (by omega : c.toNat < 256)
  rw [rendered,List.map_cons,String.ofList_cons,Entry.encoded_append,glyph,code,Char.ofNat_toNat]
  rfl

/-! One display iteration loads a byte, writes its complete glyph, then advances the pointer and the remaining BASIC length exactly once. -/

verify_text L.displayNext .. L.displayEnd
verify_text L.displayBytes .. L.displayBytes_4

abbrev displayRegs : List XReg := [.X0,.X30,.X17,.X6]

def continueAt (cs : List Char) : Int64 :=
  if cs = [] then textpc%L.displayEnd else textpc%L.displayByte

theorem testLength (short : cs.length < 256) :
    (BitVec.ofNat 64 cs.length == 0) = true ↔ cs = [] := by
  rw [beq_iff_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact List.length_eq_zero_iff

theorem displayNext (h : At n textpc%L.displayNext s m)
    (len : s.get .X6 = .ofNat 64 (cs.length+1)) (short : cs.length < 256)
    (gas : Nat) :
    ∃ t u, Frame s t displayRegs ∧ At n (continueAt cs) t u ∧
      t.get .X17 = s.get .X17 + 1 ∧ t.get .X6 = .ofNat 64 cs.length ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let t := (s.put .X17 (s.get .X17+1)).put .X6 (s.get .X6-1)
  have size : t.get .X6 = .ofNat 64 cs.length := by
    simp [t,get_put,len,BitVec.ofNat_add,BitVec.add_sub_cancel]
  have fr : Frame s t displayRegs := (Frame.refl.put (by decide)).put (by decide)
  have path : exec 3 textpc%L.displayNext s = exec 0 (continueAt cs) t := by
    rw [more (textstep%L.displayNext _),more (textstep%L.displayNext_4 _),more (textstep%L.displayNext_8 _)]
    rw [show (s.put .X17 (s.get .X17+1)).get .X6 = s.get .X6 by simp [get_put]]
    change exec 0 (if t.get .X6 != 0 then textpc%L.displayByte else textpc%L.displayEnd) t = _
    have test : (t.get .X6 != 0) = true ↔ cs ≠ [] := by
      rw [size,bne_iff_ne];exact not_congr (beq_iff_eq.symm.trans (testLength short))
    simp only [test,ne_eq,ite_not,continueAt]
  obtain ⟨u,last,k,eq⟩ := h.path path gas
  exact ⟨t,u,fr,last,by simp [t,get_put],size,k,eq⟩

theorem character (h : At n textpc%L.displayByte s m)
    (buf : Buffer m.data (s.get .X17) (c::cs)) (len : s.get .X6 = .ofNat 64 (cs.length+1))
    (short : cs.length < 256) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t displayRegs ∧ At n (continueAt cs) t u ∧
      t.get .X17 = s.get .X17 + 1 ∧ t.get .X6 = .ofNat 64 cs.length ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+32) (.running none m) = output (glyph c.toNat.toUInt8.toNat)
        (Console.cycle .terminal g (.running none u)) := by
  let a := s.put .X0 (CPU.widen c.toNat.toUInt8)
  have read : HasByte m.data (CPU.val m.data .X17) c.toNat.toUInt8 := by
    rw [h.rep.state.data.values];exact buf.head
  obtain ⟨b,hb,kb,eb⟩ := h.assign (r:=.X0) (dst:=textpc%L.displayByte_4)
    (Block.byteLoad _ .X17 read) (gas+31)
  obtain ⟨i,t,le,fr,path⟩ := draw (s:=a) (b:=c.toNat.toUInt8) (by simp [a,get_put])
  obtain ⟨g,rfl'⟩ := splitGas 28 i
  obtain ⟨d,hd,kd,ed⟩ := emitted hb.rep path (gas+g+3)
  have atNext : At n textpc%L.displayNext t d := ⟨hd,hb.area.upper kd⟩
  have ft : Frame s t displayRegs := (Frame.refl.put (by decide)).trans (fr.weaken (by decide))
  obtain ⟨z,u,fz,last,ptr,count,k,eq⟩ :=
    displayNext atNext ((fr.reg _ (by decide)).trans (by simpa [a,get_put] using len)) short (gas+g)
  rw [fr.reg _ (by decide),show a.get .X17 = s.get .X17 by simp [a,get_put]] at ptr
  refine ⟨gas+g,z,u,Nat.le_add_right _ _,ft.trans fz,last,ptr,count,kb.trans (kd.trans k),?_⟩
  rw [show gas+32 = gas+31+1 by omega,eb,show gas+31 = gas+g+3+i by omega,ed,eq]

/-! Print zero to 255 bytes and return to the saved caller without touching the source, workspace or stack. -/

theorem outputAppend {α : Type} (a b : List UInt8) (rest : Cycle α) :
    output (a ++ b) rest = output a (output b rest) := List.foldr_append

theorem displayLoop (h : At n (continueAt cs) s m)
    (buf : Buffer m.data (s.get .X17) cs) (len : s.get .X6 = .ofNat 64 cs.length)
    (short : cs.length < 256) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t displayRegs ∧ At n textpc%L.displayEnd t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+32*cs.length) (.running none m) = output (rendered cs)
        (Console.cycle .terminal g (.running none u)) := by
  induction cs generalizing s m gas with
  | nil =>
    refine ⟨gas,s,m,Nat.le_refl _,.refl,h,.refl _,?_⟩
    rw [show rendered [] = [] by decide +kernel,List.length_nil,Nat.mul_zero,Nat.add_zero]
    exact (show ∀ x : Cycle State, x = output [] x from fun _ => rfl) _
  | cons c cs ih =>
    rw [List.length_cons] at short len ⊢
    obtain ⟨l,a,b,le,fr,last,ptr,count,k,eq⟩ := character h buf len (by omega) (gas+32*cs.length)
    have tail : Buffer b.data (a.get .X17) cs := by
      rw [ptr]
      exact buf.tail.keep (h.rep.state.data.pc s.pc) (last.rep.state.data.pc a.pc) fr.mem k
    obtain ⟨j,rfl⟩ := splitGas l (32*cs.length)
    obtain ⟨g,t,u,low,ft,after,high,run⟩ := ih last tail count (by omega) j
    refine ⟨g,t,u,by omega,fr.trans ft,after,k.trans high,?_⟩
    rw [Nat.mul_succ,←Nat.add_assoc,eq,run,render_cons (buf.bytes c (by simp)),outputAppend]

abbrev byteRegs : List XReg := .X28 :: displayRegs

theorem displayBytes (h : At n textpc%L.displayBytes s m)
    (buf : Buffer m.data (s.get .X17) cs) (len : s.get .X6 = .ofNat 64 cs.length)
    (short : cs.length < 256) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t byteRegs ∧ At n (CPU.returnPC s .X30) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+(32*cs.length+3)) (.running none m) = output (rendered cs)
        (Console.cycle .terminal g (.running none u)) := by
  let a := s.put .X28 (s.get .X30)
  have f : Frame s a byteRegs := Frame.refl.put (by decide)
  have path : exec 2 textpc%L.displayBytes s = exec 0 (continueAt cs) a := by
    rw [more (textstep%L.displayBytes _),more (textstep%L.displayBytes_4 _)]
    simp only [get_put,reduceCtorEq,ite_false,len,testLength short,continueAt]
    rfl
  obtain ⟨b,hb,kb,eb⟩ := h.path path (gas+1+32*cs.length)
  have ptr : a.get .X17 = s.get .X17 := by simp [a,get_put]
  have size : a.get .X6 = .ofNat 64 cs.length := by simp [a,get_put,len]
  have input : Buffer b.data (a.get .X17) cs := by
    rw [ptr]
    exact buf.keep (h.rep.state.data.pc s.pc) (hb.rep.state.data.pc a.pc) f.mem kb
  obtain ⟨l,t,c,le,fr,last,k,eq⟩ := displayLoop hb input size short (gas+1)
  have ret : CPU.returnPC t .X28 = CPU.returnPC s .X30 := by
    rw [CPU.returnPC,fr.reg _ (by decide),show a.get .X28 = s.get .X30 by simp [a,get_put]];rfl
  obtain ⟨g,rfl⟩ := splitGas l 1
  obtain ⟨u,ready,ku,eu⟩ := last.step (textstep%L.displayEnd _) g
  rw [ret] at ready
  refine ⟨g,t,u,by omega,f.trans (fr.weaken (by decide)),ready,kb.trans (k.trans ku),?_⟩
  rw [show gas+(32*cs.length+3) = gas+1+32*cs.length+2 by omega,eb,eq,eu]

/-! The terminal counts BASIC characters. Occupying the final column and starting the next item at that margin are separate cases. -/

open Spec.Session (perform)
open Terminal (Width)

variable {cols col len : Nat} {loc : Option Nat} {k : Action.Done Unit}

abbrev wraps (cols col len : Nat) : Bool := col > 0 && col != cols && col + len > cols

def margin (cols col len : Nat) :=
  if wraps cols col len || col == cols then 0 else col

def afterRow (cols col len : Nat) :=
  if len = 0 then col else (margin cols col len + len - 1) % cols + 1

def beforeRow (cols col len : Nat) : List UInt8 :=
  if len = 0 then [] else if wraps cols col len then [13,10] else []

theorem Width.range (h : Width d cols) : cols = 40 ∨ cols = 80 := by
  obtain ⟨_,_,⟨size,_⟩|⟨size,_⟩⟩ := h
  · exact .inr size
  exact size

theorem bounded (range : cols = 40 ∨ cols = 80) (bound : col ≤ 80) :
    afterRow cols col len ≤ 80 := by
  unfold afterRow
  split
  · exact bound
  exact Nat.le_trans (Nat.mod_lt _ (by omega)) (by omega)

theorem column {env : Spec.Environment} {st : Spec.State} (next : Action.Done Nat) :
    perform .terminal st loc env Spec.Action.column next = next env st st.column := rfl

theorem renderText (x : String) : encoded (x.map displayChar) = rendered x.toList := by
  rw [rendered,←String.toList_map,String.ofList_toList]

theorem row {env : Spec.Environment} (st : Spec.State) (x : String) :
    perform .terminal st loc env (Spec.Text.row cols x) k =
      output (beforeRow cols st.column x.length) (output (rendered x.toList)
        (k env {st with column := afterRow cols st.column x.length} ())) := by
  rw [Spec.Text.row]
  by_cases empty : x.isEmpty
  · rw [ite_eq_left empty]
    have : x = "" := by simpa using empty
    subst x
    rw [show rendered "".toList = [] by decide +kernel]
    rfl
  rw [ite_eq_right empty,Action.bind,column]
  have pos : x.length ≠ 0 := by simpa using empty
  dsimp only
  rw [←renderText]
  simp only [beforeRow,afterRow,pos,ite_false,margin,wraps]
  split <;> simp only [Action.bind,Action.write,Action.setColumn] <;> rfl

end GWBasic.Proofs.Text.Print
