import GWBasic.Proofs.Text.Expression.Symbols.Heap.Letters
import GWBasic.Proofs.Text.Expression.Symbols.Bank

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put compared compared_eq)
open Interactive.Entry.Flow (head)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment)
open Spec (Code Datum Symbol)
open Temps (At)
open Calls (Space)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst next target : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d e : MachineData}
  {gas n a i j p last : Nat} {r : Fragment} {xs : Code} {c : Char} {ds : List Char} {b : UInt8}
  {st : Stack} {v : Datum} {k : Success} {rs : List XReg} {sym : Symbol} {ix : List Nat}
  {bs : List UInt8} {ret : Int64} {dim : Bool}

namespace Heap

open Spec (Binding)
open Variables (chars view)

variable {row : Binding} {older : List Binding} {x y : Word} {ptr : Nat}

/-! A mismatching byte advances to the next binding. A full match stops at the rank check. -/

theorem matchBytes {ds : List UInt8}
    (h : At n textpc%L.compareLetter s m)
    (base : s.get .X5 = .ofNat 64 ptr) (dest : s.get .X14 = .ofNat 64 p)
    (pos : s.get .X16 = .ofNat 64 i) (len : s.get .X8 = .ofNat 64 (i+bs.length))
    (small : i+bs.length ≤ 40) (lhs : ptr+i+bs.length ≤ 65536) (rhs : p+i+bs.length ≤ 65536)
    (left : bytesAt s (ptr+i) bs) (right : bytesAt s (p+i) ds)
    (eq : bs.length = ds.length) (nonempty : 0 < bs.length) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t changes ∧ At n (if bs=ds then hit else miss) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+7*bs.length) (.running none m) = Console.cycle .terminal g (.running none u) := by
  induction bs generalizing i ds s m with
  | nil => simp at nonempty
  | cons a bs ih =>
    cases ds with
    | nil => simp at eq
    | cons b ds =>
      simp only [List.length_cons,Nat.succ.injEq] at eq lhs rhs small len ⊢
      obtain ⟨l,ls⟩ := bytesAt.cons.mp left
      obtain ⟨r,rs⟩ := bytesAt.cons.mp right
      obtain ⟨v,j,fj,hj,kj,ej⟩ := letterPair h base dest pos (by omega) (by omega) l r (gas+7*bs.length+3)
      rw [show gas+7*(bs.length+1) = gas+7*bs.length+3+4 by omega,ej]
      by_cases same : a=b
      · cases same
        rw [ite_eq_left rfl] at hj
        have lens : v.get .X8 = .ofNat 64 (i+1+bs.length) := by
          rw [fj.reg _ (by decide),len];rw [show i+(bs.length+1) = i+1+bs.length by omega]
        obtain ⟨z,k,fk,hk,kk,pz,ek⟩ := increment hj ((fj.reg _ (by decide)).trans pos) lens (by omega)
          (gas+7*bs.length)
        have fr : Frame s z changes := (fj.weaken (by decide)).trans (fk.weaken (by decide))
        rw [ek]
        simp only [List.cons.injEq,true_and]
        by_cases last : bs.length = 0
        · rw [ite_eq_left last] at hk
          have ds0 := List.eq_nil_of_length_eq_zero (eq.symm.trans last)
          have bs0 := List.eq_nil_of_length_eq_zero last
          rw [ite_eq_left (bs0.trans ds0.symm)]
          exact ⟨_,z,k,by omega,fr,hk,kj.trans kk,rfl⟩
        rw [ite_eq_right last] at hk
        rw [Nat.add_assoc] at ls rs
        obtain ⟨g,t,u,le,ft,top,kt,et⟩ := ih hk ((fr.reg _ (by decide)).trans base)
          ((fk.reg _ (by decide)).trans ((fj.reg _ (by decide)).trans dest)) pz ((fk.reg _ (by decide)).trans lens)
          (by omega) (by omega) (by omega) (ls.same fr.mem) (rs.same fr.mem) eq (by omega)
        exact ⟨g,t,u,le,fr.trans ft,top,kj.trans (kk.trans kt),et⟩
      rw [ite_eq_right same] at hj
      rw [ite_eq_right (by simp [same])]
      exact ⟨_,v,j,by omega,fj.weaken (by decide),hj,kj,rfl⟩

/-! Type, array status, spelling length and characters implement the specification’s lookup key. -/

def keyOf (sym : Symbol) (ix : List Nat) (row : Binding) : Bool :=
  row.name == sym && (!row.dimensions.isEmpty) == (!ix.isEmpty)

theorem chars_injective {a b : String}
    (sa : ∀ c ∈ a.toList, c.toNat ≤ 126) (sb : ∀ c ∈ b.toList, c.toNat ≤ 126) :
    chars a = chars b ↔ a=b := by
  refine ⟨fun eq => ?_,by rintro rfl;rfl⟩
  have inv (s : String) (small : ∀ c ∈ s.toList, c.toNat ≤ 126) :
      (chars s).map (fun b => Char.ofNat b.toNat) = s.toList := by
    rw [chars,List.map_map]
    refine List.map_congr_left (g:=id) ?_ |>.trans (List.map_id _)
    intro c mem
    have := small c mem
    change Char.ofNat (c.toNat % 256) = c
    rw [Nat.mod_eq_of_lt (by omega),Char.ofNat_toNat]
  have e := (inv a sa).symm.trans ((congrArg _ eq).trans (inv b sb))
  simpa using congrArg String.ofList e

theorem key_iff (rec : Record s row older) (id : Label r last ptr sym) :
    keyOf sym ix row = true ↔ tag row.name.kind = tag sym.kind ∧
      (row.dimensions.length = 0 ↔ ix.length = 0) ∧ row.name.name.length = sym.name.length ∧
      chars sym.name = chars row.name.name := by
  rw [keyOf, Bool.and_eq_true,beq_iff_eq,beq_iff_eq,code_eq,chars_injective id.chars rec.fields.2.2.1]
  have empty : (!row.dimensions.isEmpty) = (!ix.isEmpty) ↔
      (row.dimensions.length=0 ↔ ix.length=0) := by
    cases row.dimensions <;> cases ix <;> simp
  rw [empty]
  constructor
  · rintro ⟨eq,arr⟩
    rw [eq]
    exact ⟨rfl,arr,rfl,rfl⟩
  · rintro ⟨ty,arr,_,name⟩
    have pair (x y : Symbol) (a : x.kind = y.kind) (b : y.name = x.name) : x=y := by
      cases x;cases y;exact Symbol.mk.injEq .. |>.mpr ⟨b.symm,a⟩
    exact ⟨pair _ _ ty name,arr⟩

theorem fieldByte (i : Nat) (lt : i ≤ 40) : CPU.widen i.toUInt8 = .ofNat 64 i := by
  rw [Entry.Packed.widen_nat,show i.toUInt8.toNat = i from Nat.mod_eq_of_lt (by omega : i < 256)]

theorem widthEq (a b : Nat) (ha : a ≤ 40) (hb : b ≤ 40) :
    (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a=b := by
  rw [←BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem Record.kind (rec : Record s row older) :
    s.read (.ofNat 64 (start row older+2)) = codeOf row.name :=
  rec.header 2 (by simp [littleEndian])

theorem Record.rank (rec : Record s row older) :
    s.read (.ofNat 64 (start row older+3)) = row.dimensions.length.toUInt8 :=
  rec.header 3 (by simp [littleEndian])

theorem Record.length (rec : Record s row older) :
    s.read (.ofNat 64 (start row older+4)) = row.name.name.length.toUInt8 :=
  rec.header 4 (by simp [littleEndian])

theorem Record.link (rec : Record s row older) :
    bytesAt s (start row older) (littleEndian (Variables.address older) 2) :=
  (bytesAt.append.mp rec.header).1

theorem Record.same (rec : Record s row older) (mem : t.mem = s.mem) : Record t row older := by
  have eq : view t = view s := by funext i;simp only [view,CPU.State.read,mem]
  exact ⟨rec.fits,eq.symm ▸ rec.fields⟩

/-! Check the physical type, scalar or array flag, and length tests before comparing characters. -/

verify_text L.matchSymbol .. L.matchSymbol
verify_text L.matchSymbol_12 .. L.matchSymbol_16
verify_text L.matchSymbol_24 .. L.matchScalar
verify_text L.matchName_4 .. L.matchName_16

abbrev rankPC : Int64 := textpc%L.matchSymbol_20
abbrev sizePC : Int64 := textpc%L.matchName
abbrev lettersPC : Int64 := textpc%L.matchName_12

theorem typeTest (value : s.get .X0 = tag row.name.kind) (ty : s.get .X15 = tag sym.kind) :
    ∃ t, Frame s t [] ∧ Path 2 textpc%L.matchSymbol_12 s
      (if tag row.name.kind = tag sym.kind then rankPC else miss) t := by
  have p := steps% L.matchSymbol_12 .. L.matchSymbol_16 from s
  refine ⟨compared s .X0 (s.get .X15 <<< (0:Nat)),Frame.refl.cmp,?_⟩
  simpa [compared_eq,ty,value,rankPC,miss] using p

theorem sizeTest (value : s.get .X0 = .ofNat 64 i) (len : s.get .X8 = .ofNat 64 j)
    (li : i ≤ 40) (lj : j ≤ 40) :
    ∃ t, Frame s t [] ∧ Path 2 textpc%L.matchName_4 s (if i=j then lettersPC else miss) t := by
  have p := steps% L.matchName_4 .. L.matchName_8 from s
  refine ⟨compared s .X0 (s.get .X8 <<< (0:Nat)),Frame.refl.cmp,?_⟩
  simpa [compared_eq,len,value,widthEq i j li lj,lettersPC,miss] using p

theorem arrayTest (value : s.get .X0 = .ofNat 64 i) (count : s.get .X7 = .ofNat 64 j)
    (li : i ≤ 2) (lj : j ≤ 2) :
    Path 3 textpc%L.matchSymbol_24 s (if (i=0 ↔ j=0) then sizePC else miss) s := by
  have step := Path.step (textstep%L.matchSymbol_24 s)
  have a : (s.get .X0 = 0) ↔ i=0 := by rw [value];exact widthEq i 0 (by omega) (by decide)
  have b : (s.get .X7 = 0) ↔ j=0 := by rw [count];exact widthEq j 0 (by omega) (by decide)
  by_cases left : i=0
  · rw [ite_eq_left (beq_iff_eq.mpr (a.mpr left))] at step
    have q := extendStep step (textstep%L.matchScalar _)
    apply Path.extend (n:=2) _ (by decide)
    simp only [left,true_iff,←b]
    simpa [miss,sizePC] using q
  rw [ite_eq_right (mt beq_iff_eq.mp (mt a.mp left))] at step
  have q := extendStep step (textstep%L.matchSymbol_28 _)
  by_cases right : j=0
  · rw [ite_eq_left (beq_iff_eq.mpr (b.mpr right))] at q
    simp only [left,right,iff_true,↓reduceIte]
    exact q.extend (by decide)
  rw [ite_eq_right (mt beq_iff_eq.mp (mt b.mp right))] at q
  simp only [left,right,iff_self,↓reduceIte]
  exact extendStep q (textstep%L.matchSymbol_32 _)

/-! The saved source pointer and type survive evaluation of nested array indices. -/

variable {ctx : Context st dst ret}

structure Query (ptr : Nat) (dim : Bool) (sym : Symbol) (ix : List Nat) (s : CPU.State) : Prop where
  mode : s.get .X3 = flag dim
  name : s.get .X5 = .ofNat 64 ptr
  rank : s.get .X7 = .ofNat 64 ix.length
  length : s.get .X8 = .ofNat 64 sym.name.length
  kind : s.get .X15 = tag sym.kind

theorem Query.keep (q : Query ptr dim sym ix s) (fr : Frame s t rs)
    (keep : ∀ r ∈ [XReg.X3,.X5,.X7,.X8,.X15], r ∉ rs := by decide) : Query ptr dim sym ix t :=
  ⟨(fr.reg _ (keep _ (by decide))).trans q.mode,(fr.reg _ (keep _ (by decide))).trans q.name,
    (fr.reg _ (keep _ (by decide))).trans q.rank,(fr.reg _ (keep _ (by decide))).trans q.length,
    (fr.reg _ (keep _ (by decide))).trans q.kind⟩

verify_text L.selectName_4 .. L.selectName_4

theorem select (h : Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix)
    n xs textpc%L.selectName s m) (rank : s.get .X7 = .ofNat 64 ix.length) (gas : Nat) :
    ∃ t u, Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix) n xs textpc%L.matchSymbol t u ∧
      Query ptr dim sym ix t ∧ t.get .X19 = .ofNat 64 (Variables.address env.bindings) ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have sp : Space m.data ctx.p := Space.live h
  have ss := slots h
  have a := (ss (ctx.p+32) (.ofNat 64 ptr) (by simp [Context.slots])).2.2
  have b := (ss (ctx.p+40) (flag dim) (by simp [Context.slots])).2.2
  have lo := sp.lower
  have hi := ctx.upper
  have le := ctx.offset
  have c := (ss (ctx.p+48) (.ofNat 64 sym.name.length) (by simp [Context.slots])).2.2
  have d := (ss (ctx.p+56) (tag sym.kind) (by simp [Context.slots])).2.2
  obtain ⟨l,hl,kl,el⟩ := Calls.two h.machine sp .X5 .X3 32 a b (gas+3)
  obtain ⟨v,hv,kv,ev⟩ := hl.step (textstep%L.selectName_4 _) (gas+2)
  have f := kl.trans kv
  obtain ⟨z,hz,kz,ez⟩ := Calls.two hv (sp.keep f) .X8 .X15 48
    (c.keep (by omega) f) (d.keep (by omega) f) (gas+1)
  have g := f.trans kz
  have head : HasWord z.data 65952 (Variables.address env.bindings) :=
    (g.memory _ _ (by decide) (by decide)).trans h.active.saved.variables.head
  obtain ⟨u,hu,ku,eu⟩ := hz.assign (loadHead hz.area.base head) gas
  have base : s.get .X25 = 0 := h.machine.rep.safe.base
  refine ⟨_,u,h.move (rs:=[.X3,.X5,.X8,.X15,.X19]) (by keep_registers) hu (g.trans ku),
    ?_,by simp [get_put],el.trans (ev.trans (ez.trans eu))⟩
  constructor <;> simp [get_put,base,rank]

end Heap
end GWBasic.Proofs.Text.Expression.Symbols
