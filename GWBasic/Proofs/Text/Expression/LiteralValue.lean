import GWBasic.Proofs.Text.Expression.LiteralBytes
import GWBasic.Proofs.Text.Expression.Skip
import GWBasic.Proofs.Text.Expression.Finish

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Interactive.Entry.Flow (packed head size)
open Statement (Cursor delimiter)
open Control (Tokens)
open Spec (Code spaces)

variable {w : Spec.Workspace} {dst : Int64} {s t : CPU.State} {m u : MachineState} {d : MachineData}
  {gas : Nat} {ys : Code} {last : Nat} {a n need : Nat} {c : Char}

namespace Literal

open Temps (At Kept ptr)
open High (HasByte)
open Interactive.Entry.Store (Text Printable)
open Interactive.Entry (leading compared compared_eq compared_ge)
open Control.Reference (keep)
open Control.Path (nextRegs exec more)

variable {e : MachineData} {p q : Word} {b : UInt8} {cs : List Char} {closed : Bool}
  {bs : List UInt8}

/-! The copy loop accepts a non-quote printable character, checks
the length byte and advances by ten instructions. -/

abbrev copyRegs : List XReg := [.X4,.X1,.X19]
abbrev charBytes (cs : List Char) := cs.map (·.toNat.toUInt8)

theorem one (h : At (n+1) textpc%L.literalCharacter s m) (small : n < 256)
    (slot : Slot n s) (cur : Cursor last (b::c.toNat.toUInt8::bs) s)
    (print : Printable c) (inside : c ≠ '"') (copied : Copied m.data n cs)
    (len : cs.length+1 < 256) (count : s.get .X19 = .ofNat 64 cs.length) (gas : Nat) :
    ∃ t u, Frame s t copyRegs ∧ At (n+1) textpc%L.literalCharacter t u ∧
      Kept n m.data u.data ∧ Cursor last (c.toNat.toUInt8::bs) t ∧
      Copied u.data n (cs++[c]) ∧ t.get .X19 = .ofNat 64 (cs.length+1) ∧
      Console.cycle .terminal (gas+10) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,v,fr,h1,here,k1,x1⟩ := read h cur (gas+7)
  have size := Interactive.Entry.Store.printable_byte print
  have nz : (c.toNat.toUInt8::bs).headD 0 ≠ 0 := by
    change c.toNat.toUInt8 ≠ 0
    intro eq
    rw [eq] at size
    have := print.1
    change 0 = c.toNat at size;omega
  rw [ite_eq_right nz] at h1
  let d := compared a .X1 34
  let e := d.put .X19 (d.get .X19 + 1)
  let t := compared e .X19 256
  have ch : a.get .X1 = CPU.widen c.toNat.toUInt8 := here.head
  have plain : d.equal ≠ true := by
    intro eq
    rw [show d.equal = (a.get .X1 == 34) from rfl,ch,beq_iff_eq] at eq
    have byte := (by decide +kernel : ∀ b : UInt8, CPU.widen b = 34 → b = 34) _ eq
    rw [byte] at size
    exact inside (Char.ext (UInt32.toNat_inj.mp size.symm))
  have updated : e.get .X19 = .ofNat 64 (cs.length+1) := by
    unfold e
    rw [get_put,ite_eq_left rfl,show d.get .X19 = a.get .X19 from rfl,
      fr.reg _ (by decide),count,BitVec.ofNat_add];rfl
  have good : t.ge ≠ true := by
    unfold t
    intro ge
    rw [compared_ge,updated,decide_eq_true_eq,BitVec.le_def,BitVec.toNat_ofNat] at ge
    change 256 ≤ _ at ge;omega
  have keep : Frame a t [.X19] := by unfold t e d;keep_registers
  obtain ⟨w,h2,k2,x2⟩ := h1.path (cost := 5) (by
    rw [more (textstep%L.literalCharacter_12 a),more (textstep%L.literalCharacter_16 d),ite_eq_right plain,
      more (textstep%L.literalCharacter_20 d),more (textstep%L.literalCharacter_24 e),
      more (textstep%L.literalCharacter_28 t),ite_eq_right good]) (dst := textpc%L.literalCharacter_32)
      (t := t) (gas+2)
  have all : Frame s t copyRegs := (fr.weaken (by decide)).trans (keep.weaken (by decide))
  have cpy := copied.keep small (by omega) (k1.trans k2)
  obtain ⟨z,h3,k3,bytes,x3⟩ := write h2 small (slot.keep all) ((keep.reg _ (by decide)).trans ch) cpy
    len updated (gas+1)
  obtain ⟨u,h4,k4,x4⟩ := h3.step (textstep%L.literalCharacter_36 t) gas
  exact ⟨t,u,all,h4,((Kept.upper (k1.trans k2)).trans k3).trans (.upper k4),
    Control.Reference.keep here keep,bytes.keep small (by simpa using len) k4,updated,
    ((x1.trans x2).trans x3).trans x4⟩

/-! Copy the literal bytes in order, preserving earlier temporary
slots and leaving the cursor just before the delimiter. -/

theorem loop {pre : List Char} (h : At (n+1) textpc%L.literalCharacter s m) (small : n < 256)
    (slot : Slot n s) (cur : Cursor last (b::(charBytes cs ++ bs)) s) (print : Text cs)
    (inside : ∀ c ∈ cs, c ≠ '"') (copied : Copied m.data n pre)
    (len : pre.length + cs.length < 256) (count : s.get .X19 = .ofNat 64 pre.length) (gas : Nat) :
    ∃ t u v, Frame s t copyRegs ∧ At (n+1) textpc%L.literalCharacter t u ∧
      Kept n m.data u.data ∧ Cursor last (v::bs) t ∧
      Copied u.data n (pre ++ cs) ∧ t.get .X19 = .ofNat 64 (pre ++ cs).length ∧
      Console.cycle .terminal (gas+cs.length*10) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  induction cs generalizing s m b pre with
  | nil =>
    rw [List.append_nil]
    exact ⟨s,m,b,.refl,h,.upper (.refl _),cur,copied,count,rfl⟩
  | cons c cs ih =>
    rw [List.length_cons] at len
    obtain ⟨a,p,fa,atA,ka,here,written,added,first⟩ := one h small slot
      (bs := charBytes cs ++ bs) cur (print c (by simp)) (inside c (by simp)) copied
      (by omega) count (gas+cs.length*10)
    obtain ⟨t,u,v,ft,atT,kt,last,rest,total,second⟩ := ih atA (slot.keep fa) here print.tail
      (fun d hd => inside d (by simp [hd])) written (by simp;omega) (by simpa using added)
    rw [List.append_assoc,List.singleton_append] at rest total
    rw [List.length_cons,Nat.succ_mul,←Nat.add_assoc]
    exact ⟨t,u,v,fa.trans ft,atT,ka.trans kt,last,rest,total,first.trans second⟩

abbrev beginRegs : List XReg := [.X30,.X0,.X16,.X17,.X15,.X19]

theorem startCopy (h : At n textpc%L.literalString s m) (small : n < 256) (gas : Nat) :
    ∃ t u, Frame s t beginRegs ∧ At (n+1) textpc%L.literalCharacter t u ∧
      Kept n m.data u.data ∧ Slot n t ∧ t.get .X19 = 0 ∧
      Console.cycle .terminal (gas+12) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,h1,k1,x1⟩ := h.step (textstep%L.literalString s) (gas+11)
  obtain ⟨v,p,fr,h2,idx,base,tag,_,k2,x2⟩ := Temps.allocate h1 small (gas+1)
  have link : CPU.returnPC (s.put .X30 textpc%L.literalString_4) .X30 = textpc%L.literalString_4 := by
    simp [CPU.returnPC,get_put];rfl
  rw [link] at h2
  obtain ⟨u,h3,k3,x3⟩ := h2.step (textstep%L.literalString_4 v) gas
  have slot : Slot n v := ⟨tag,idx,base⟩
  have first : Frame s (s.put .X30 textpc%L.literalString_4) beginRegs := Frame.refl.put (by decide)
  refine ⟨_,u,(first.trans (fr.weaken (by decide))).put (by decide),h3,
    ((Kept.upper k1).trans k2).trans (.upper k3),slot.keep (rs := [.X19])
      (Frame.refl.put (by decide)),by simp [get_put],(x1.trans x2).trans x3⟩

/-! A closing double quote advances X4 once more. A terminator
leaves X4 on the terminating zero. Both routes set the length byte
before skipping spaces. -/

theorem close (h : At n textpc%L.literalCharacter s m)
    (cur : Cursor last (b::packed (ending closed ys)) s)
    (terminal : closed = false → ys = []) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t advanceRegs ∧ At n textpc%L.literalEnd t u ∧
      PointerAt last (packed ys) t ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+6) (.running none m) = Console.cycle .terminal g (.running none u) := by
  cases closed with
  | false =>
    obtain rfl := terminal rfl
    obtain ⟨t,u,fr,last,here,upper,eq⟩ := read (bs := []) h cur (gas+3)
    rw [ite_eq_left (by rfl)] at last
    exact ⟨_,t,u,by omega,fr,last,⟨here.fits,here.size,here.data,here.ptr⟩,upper,eq⟩
  | true =>
    obtain ⟨a,v,fr,h1,here,upper,eq⟩ := read (bs := 34::packed ys) h cur (gas+3)
    rw [ite_eq_right (by exact nofun)] at h1
    let d := compared a .X1 34
    have test : d.equal = true := by
      unfold d
      rw [compared_eq,here.head];rfl
    let t := d.put .X4 (d.get .X4 + 1)
    have path : exec 3 textpc%L.literalCharacter_12 a = exec 0 textpc%L.literalEnd t := by
      rw [more (textstep%L.literalCharacter_12 a),more (textstep%L.literalCharacter_16 d),
        ite_eq_left test,more (textstep%L.literalClose d)]
    obtain ⟨u,last,k,step⟩ := h1.path path gas
    exact ⟨gas,t,u,by omega,fr.cmp.put (by decide),last,
      PointerAt.drop (here.keep Frame.refl.cmp),upper.trans k,eq.trans step⟩

theorem setLength (h : At (n+1) textpc%L.literalEnd s m)
    (small : n < 256) (slot : Slot n s) (copy : Copied m.data n cs)
    (len : cs.length < 256) (count : s.get .X19 = .ofNat 64 cs.length)
    (bytes : Text cs) (gas : Nat) :
    ∃ u, At (n+1) textpc%L.literalEnd_4 s u ∧ Kept n m.data u.data ∧
      StringAt u.data (.ofNat 64 n) (String.ofList cs) ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have eq : CPU.byte (s.get .X19) = cs.length.toUInt8 := by
    rw [count]
    unfold CPU.byte
    simp [Nat.toUInt8];rfl
  obtain ⟨u,after,length,k,other,run⟩ := h.field (j := 0) small (by decide) slot.base .X19 eq gas
  have copied := copy.finish small len other
  refine ⟨u,after,k,⟨by rw [BitVec.toNat_ofNat];omega,by simpa using len,?_,?_,?_⟩,run⟩
  · intro c mem;rw [String.toList_ofList] at mem
    have := (bytes c mem).2;omega
  · simp only [String.length_ofList]
    simpa [HasByte,ptr,address] using length
  · intro j bound
    simp only [Variables.chars,String.toList_ofList,List.length_map] at bound
    simp only [Variables.chars,String.toList_ofList,List.getElem_map]
    exact copied j bound

/-! A freshly allocated literal returns a valid string at atomReady.
The charge includes both the bytes copied and any trailing spaces. -/

abbrev resultRegs : List XReg := beginRegs ++ copyRegs ++ nextRegs

theorem packedText (cs : List Char) (closed : Bool) (ys : Code) :
    packed (quote :: text cs closed ys) = 34 :: (charBytes cs ++ packed (ending closed ys)) := by
  suffices packed (text cs closed ys) = charBytes cs ++ packed (ending closed ys) from congrArg (34 :: ·) this
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg (c.toNat.toUInt8 :: ·) ih

theorem complete (h : At (n+1) textpc%L.literalEnd s m) (small : n < 256)
    (slot : Slot n s) (copy : Copied m.data n cs) (len : cs.length < 256)
    (count : s.get .X19 = .ofNat 64 cs.length) (bytes : Text cs)
    (valid : Tokens ys) (ptr : PointerAt last (packed ys) s)
    (gas : Nat) :
    ∃ t u, Frame s t nextRegs ∧ At (n+1) textpc%L.atomReady t u ∧ Kept n m.data u.data ∧
      Cursor last (packed (spaces ys)) t ∧ ValueAt n (n+1) t u.data (.str (String.ofList cs)) ∧
      Console.cycle .terminal (gas+8+leading (packed ys)*5) (.running none m) =
        Console.cycle .terminal gas (.running none u) := by
  obtain ⟨v,h1,k1,string,x1⟩ := setLength h small slot copy len count bytes (gas+1+6+leading (packed ys)*5)
  obtain ⟨t,z,fr,h2,here,k2,x2⟩ := h1.skip (dst := textpc%L.literalEnd_8) valid ptr
    (textstep%L.literalEnd_4 s) (gas+1)
  obtain ⟨u,h3,k3,x3⟩ := h2.step (textstep%L.literalEnd_8 t) gas
  have final := slot.keep fr
  have ret : Returned t u.data (.str (String.ofList cs)) := by
    apply Returned.str final.tag
    rw [final.idx]
    exact string.keep (k2.trans k3)
  refine ⟨t,u,fr,h3,k1.trans (.upper (k2.trans k3)),here,
    ⟨ret,fun _ _ => by rw [final.idx,BitVec.toNat_ofNat];omega⟩,?_⟩
  rw [show gas+8+leading (packed ys)*5 = gas+1+6+leading (packed ys)*5+1 by omega]
  exact (x1.trans x2).trans x3

theorem run (h : At n textpc%L.literalString s m)
    (legal : Span cs closed ys) (valid : Tokens ys)
    (cur : Cursor last (packed (quote :: text cs closed ys)) s)
    (small : n < 256) (len : cs.length < 256)
    (pay : need + 26 + cs.length*10 + leading (packed ys)*5 ≤ gas) :
    ∃ g t u, need ≤ g ∧ Frame s t resultRegs ∧ At (n+1) textpc%L.atomReady t u ∧
      Kept n m.data u.data ∧ Cursor last (packed (spaces ys)) t ∧
      ValueAt n (n+1) t u.data (.str (String.ofList cs)) ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  rw [packedText] at cur
  obtain ⟨first,rfl⟩ := splitGas gas 12
  obtain ⟨a,p,fa,h1,k1,slot,count,x1⟩ := startCopy h small first
  obtain ⟨second,rfl⟩ := splitGas first (cs.length*10)
  obtain ⟨d,q,b,fd,h2,k2,here,copy,size,x2⟩ := loop (pre := []) h1 small slot (keep cur fa)
    legal.printable legal.inside (by simp [Copied]) (by simpa) count second
  obtain ⟨third,rfl⟩ := splitGas second 6
  obtain ⟨j,e,v,le,fe,h3,ptr,k3,x3⟩ := close h2 here legal.final third
  have frame : Frame a e copyRegs := fd.trans (fe.weaken (by decide))
  have reg : e.get .X19 = .ofNat 64 cs.length := (fe.reg _ (by decide)).trans size
  obtain ⟨g,rfl⟩ := splitGas j (8+leading (packed ys)*5)
  obtain ⟨t,u,ft,h4,k4,tail,val,x4⟩ := complete h3 small (slot.keep frame)
    (Copied.keep (cs := cs) copy small len k3) len reg legal.printable valid ptr g
  rw [←Nat.add_assoc] at x3
  have all : Frame s t resultRegs :=
    ((fa.weaken (by decide)).trans (frame.weaken (by decide))).trans (ft.weaken (by decide))
  exact ⟨g,t,u,by omega,all,h4,((k1.trans k2).trans (.upper k3)).trans k4,tail,val,
    ((x1.trans x2).trans x3).trans x4⟩

end Literal
end GWBasic.Proofs.Text.Expression
