import GWBasic.Proofs.Text.Expression.Symbols.ReadNumber
import GWBasic.Proofs.Text.Expression.Symbols.CopyLoop
import GWBasic.Proofs.Text.Expression.Symbols.Return

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas compared compared_eq get_compared)
open Interactive.Entry.Flow (size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment)
open Spec (Code Datum Symbol)
open Spec.Session (perform)
open Temps (Kept)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst target : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d e : MachineData}
  {gas n a i j p last fuel : Nat} {P : Invariant} {r : Fragment} {xs zs : Code} {c : Char}
  {cs : List Char} {b : UInt8} {letter : Fin 26} {st : Stack} {v : Datum} {pending : Spec.Pending}
  {k : Success} {sym : Symbol} {ix : List Nat}

/-! Read a string variable into a fresh slot, keeping every earlier temporary alive. -/

section
variable {x : String}

verify_text L.readString .. L.readString_4

abbrev copied : List XReg := .X19 :: .X20 :: Temps.allocated

theorem readString (h : Top w env shadow r loc lines last dst st n xs textpc%L.readVariable_4 s m)
    (len : s.get .X15 = 1) (pos : s.get .X19 = .ofNat 64 i)
    (fit : i+256 ≤ 65536) (short : x.length ≤ 255) (chars : ∀ c ∈ x.toList, c.toNat ≤ 255)
    (buf : bytesAt s i (Copy.data x)) (room : n+1+(args xs).length ≤ 255) (gas : Nat) :
    ∃ t u, Top w env shadow r loc lines last dst st (n+1) xs textpc%L.atomReady t u ∧
      ValueAt st.floor (n+1) t u.data (.str x) ∧
      Console.cycle .terminal (gas+5*x.length+18) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let g := gas+5*x.length+3
  have small : n < 256 := by omega
  let a := compared s .X15 1
  have fa : Frame s a [] := Frame.refl.cmp
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.readVariable_4 s) (g+14)
  obtain ⟨d,hd,kd,ed⟩ := hb.step (textstep%L.readVariable_8 a) (g+13)
  rw [ite_eq_left (by rw [show a = compared s .X15 1 from rfl,compared_eq,len];decide)] at hd
  obtain ⟨q,y,fq,hy,idx,dest,tag,_,ky,ey⟩ := Temps.call hd small (dst:=textpc%L.readString_4)
    (textstep%L.readString _) (g+2)
  obtain ⟨z,hz,kz,ez⟩ := hy.step (textstep%L.readString_4 _) (g+1)
  have p : q.get .X25 + (q.get .X19 <<< 0) = .ofNat 64 i := by
    have this : q.get .X25 = 0 := hy.rep.safe.base
    simp [this,fq.reg .X19 (by decide),a,get_compared,pos]
  rw [p] at hz
  let v := q.put .X19 (.ofNat 64 i)
  have fv : Frame s v copied :=
    ((fa.weaken (by decide)).trans (fq.weaken (by decide))).put (by decide)
  have data : CPU.DataRep v z.data := hz.rep.state.data.pc v.pc
  have read := data.mem (.ofNat 64 i) (by rw [BitVec.toNat_ofNat];omega)
  have first : s.read (.ofNat 64 i) = x.length.toUInt8 := (bytesAt.cons.mp buf).1
  have read' : Mem.loadBytes z.data.dmem (CPU.val z.data .X19) 1 = some [x.length.toUInt8] := by
    rw [data.values,get_put,ite_eq_left rfl,read]
    rw [CPU.State.read,small_mask (by omega : i < 65536)] at first
    rw [show v.mem = s.mem from fv.mem,first]
  obtain ⟨e,he,ke,ee⟩ := hz.assign (r:=.X20) (by exact Block.byteLoad .X20 .X19 read') g
  let l := v.put .X20 (CPU.widen x.length.toUInt8)
  have fl : Frame s l copied := fv.put (by decide)
  have span : Copy.Span l e.data n i x x.length := by
    refine ⟨⟨small,short,chars,?_⟩,fit,by rw [Copy.length];omega,buf.same fl.mem,?_,?_,?_⟩
    · intro j lt le;rw [Copy.length] at lt;omega
    · simp [l,v,get_put]
    · simp [l,v,get_put,dest]
    · rw [get_put,ite_eq_left rfl];rw [Entry.Packed.widen_nat,show x.length.toUInt8.toNat = x.length from Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t,u,ft,last',slot,ku,eu⟩ := Copy.loop he span gas
  have fr := fl.trans (ft.weaken (by decide))
  have k := (((Kept.upper (kb.trans kd)).trans ky).trans (.upper (kz.trans ke))).trans ku
  have index : t.get .X17 = .ofNat 64 n := by rw [ft.reg _ (by decide)];simp [get_put,idx]
  have code : t.get .X15 = 1 := by rw [ft.reg _ (by decide)];simp [get_put,tag]
  refine ⟨t,u,h.advance fr last' k h.input (Control.Reference.keep h.cursor fr) room,
    ⟨.str code ?_,?_⟩,eb.trans (ed.trans (ey.trans (ez.trans (ee.trans eu))))⟩
  · rw [index];exact slot
  · intro str _;rw [index,BitVec.toNat_ofNat];have := h.stack.floor;omega

end

/-! Complete a variable read after lookup has returned an address and type. -/

section
open Spec.Action (fetch)

variable {ret : Int64} {ctx : Context st dst ret} {ptr : Nat}

theorem finishRead (h : Top w env shadow r loc lines last dst st n xs textpc%L.readVariable_4 s m)
    (val : Cell s i v) (pos : s.get .X19 = .ofNat 64 i) (len : s.get .X15 = tag (typeOf v))
    (cap : n+1+(args xs).length ≤ 255)
    (enough : budget st xs + 1300 ≤ gas) (used : Consumed zs xs)
    (cont : Next P w shadow r loc lines last dst st zs pending k) :
    Matches (Related P) (k env (env.state w pending) (v,args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  cases val with
  | num fit buf =>
    obtain ⟨j,rfl⟩ := splitGas gas 63
    obtain ⟨g,t,u,le,top,val,eq⟩ := readNumber h len pos fit buf j
    rw [eq]
    exact cont used top val (by omega)
  | @str x fit short chars buf =>
    obtain ⟨j,rfl⟩ := splitGas gas (5*x.length+18)
    obtain ⟨t,u,top,val,eq⟩ := readString h len pos fit short chars buf cap j
    rw [←Nat.add_assoc j,eq]
    exact cont used top val (by omega)

theorem readBank (h : Top w env shadow r loc lines last target
      (ctx.stack ptr false sym []) n xs textpc%L.skipNameSpace_40 s m)
    (back : ret = textpc%L.readVariable_4)
    (id : Label r last ptr sym) (scalarCase : (sym.scalar []).isSome)
    (width : s.get .X15 = tag sym.kind) (cap : n+1+(args xs).length ≤ 255)
    (enough : budget st xs + 1316 ≤ gas) (used : Consumed zs xs)
    (cont : Next P w shadow r loc lines last dst st zs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (fetch w sym [])
        (fun e state v => k e state (v,args xs)))
      (Console.cycle .terminal gas (.running none m)) := by
  subst ret
  obtain ⟨j,rfl⟩ := splitGas gas 12
  obtain ⟨letter,ty,ok,g,a,b,le,hb,pos,code,eb⟩ := bank h id scalarCase width j
  obtain ⟨q,rfl⟩ := splitGas g 4
  obtain ⟨t,u,fr,top,_,eu⟩ := release hb q
  obtain ⟨val,kind⟩ := scalar top letter ty
  rw [eb,eu,fetch,ok]
  apply finishRead top val ((fr.reg _ (by decide)).trans pos) _ cap (by omega) used cont
  rw [typeOf,kind]
  exact (fr.reg _ (by decide)).trans code

end

/-! Reduce variable syntax in primary to the shared subscript and fetch operations. -/

section
open Spec.Expression (indices)
open Spec.Action (fetch)

variable {done : Action.Done (List Nat × Code)}

def value (w : Spec.Workspace) (fuel : Nat) (sym : Symbol) (xs : Code) :
    Spec.Action (Datum × Code) := do
  let .char '(' :: ts := xs | return (← fetch w sym [], xs)
  let (ix, rest) ← indices w fuel ts
  return (← fetch w sym ix, rest)

theorem primary (id : Name r letter cs xs) :
    perform .terminal (env.state w pending) loc env
      (Spec.Expression.primary w (fuel+1) (args (source letter cs xs))) k =
    perform .terminal (env.state w pending) loc env
      (value w fuel (symbol env letter cs xs) (args (following xs))) k := by
  let done : Action.Done (Symbol × Code) :=
    fun e state p => perform .terminal state loc e (value w fuel p.1 p.2) k
  refine Eq.trans ?_ (read (w:=w) (env:=env) (pending:=pending) (loc:=loc) id done)
  have parsed := id.read
  rw [id.split] at parsed ⊢
  change Spec.identifier (.char (initial letter) :: text cs (args xs)) = _ at parsed
  have special : (initial letter) ≠ '"' ∧ (initial letter) ≠ '-' ∧ (initial letter) ≠ '+' ∧
      (initial letter) ≠ '(' :=
    (by decide +kernel : ∀ i : Fin 26, initial i ≠ '"' ∧ initial i ≠ '-' ∧ initial i ≠ '+' ∧
      initial i ≠ '(') letter
  change perform _ _ _ _ (Spec.Expression.primary w (fuel+1)
    (.char (initial letter) :: text cs (args xs))) _ = _
  rw [Spec.Expression.primary]
  · simp only [alpha,ite_true,parsed,Bool.eq_false_iff.mpr id.plain,Bool.false_eq_true,ite_false]
    rw [Action.bind]
    rfl
  all_goals simp [special.1,special.2.1,special.2.2.1,special.2.2.2]

theorem plain (no : ¬∃ ts, xs = .char '(' :: ts) :
    perform .terminal (env.state w pending) loc env (value w fuel sym xs) k =
      perform .terminal (env.state w pending) loc env (fetch w sym [])
        (fun e state v => k e state (v,xs)) := by
  rw [value,Action.bind]
  · rfl
  · exact fun ts e => no ⟨ts,e⟩

theorem subscript :
    perform .terminal (env.state w pending) loc env (value w fuel sym (.char '(' :: xs)) k =
      perform .terminal (env.state w pending) loc env (indices w fuel xs)
        (fun e state p => perform .terminal state loc e (fetch w sym p.1)
          (fun e' state' v => k e' state' (v,p.2))) := by
  rw [value,Action.bind]
  congr 1
  funext e s arg
  cases arg
  simp only [Action.bind]
  rfl

end

/-! Separate the binding-table search from evaluation of the name, subscripts and resulting cell. -/

open Spec.Action (fetch resolve)

variable {ret : Int64} {ctx : Context st dst ret} {ptr : Nat} {done : Action.Done (List Nat × Code)}

/-- The selected cell has a stable address. Its offset depends on the
older records, so prepending a new record leaves the address unchanged. -/
structure Selected (env : Spec.Environment) (sym : Symbol) (ix : List Nat)
    (b : Spec.Binding) (j i : Nat) : Prop where
  name : b.name = sym
  found : env.lookup sym (!ix.isEmpty) = some b
  index : b.offset ix = pure j
  valid : j < b.cells.size
  address : ∃ older, List.IsSuffix (b::older) env.bindings ∧
    i = Variables.address (b::older) + 56 + j * b.name.size

def Resolved (P : Invariant) (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) (dst ret : Int64) (st : Stack) (n : Nat) (xs : Code)
    (sym : Symbol) (ix : List Nat) (pending : Spec.Pending) (done : Action.Done (Spec.Binding × Nat)) : Prop :=
  ∀ {env i s m gas} (b : Spec.Binding) (j : Nat),
    Top w env shadow r loc lines last dst st n xs ret s m →
    s.get .X19 = .ofNat 64 i → s.get .X15 = tag (typeOf (b.cells[j]?.getD sym.zero)) →
    Cell s i (b.cells[j]?.getD sym.zero) → Selected env sym ix b j i → budget st xs + 1300 ≤ gas →
    Matches (Related P) (done env (env.state w pending) (b,j))
      (Console.cycle .terminal gas (.running none m))

def Resolve (P : Invariant) : Prop :=
  ∀ {w shadow env r loc lines last dst ret st ptr sym ix n xs s m gas target}
    (ctx : Context st dst ret) (pending : Spec.Pending) (done : Action.Done (Spec.Binding × Nat)),
    Label r last ptr sym → Indices ix →
    Top w env shadow r loc lines last target (ctx.stack ptr false sym ix) n xs textpc%L.selectName s m →
    s.get .X7 = .ofNat 64 ix.length → budget st xs + 475000 ≤ gas →
    Resolved P w shadow r loc lines last dst ret st n xs sym ix pending done →
    Matches (Related P) (perform .terminal (env.state w pending) loc env (resolve w sym ix) done)
      (Console.cycle .terminal gas (.running none m))

theorem fetchNamed (lookup : Resolve P)
    (h : Top w env shadow r loc lines last target (ctx.stack ptr false sym ix)
      n xs textpc%L.selectName s m)
    (back : ret = textpc%L.readVariable_4)
    (id : Label r last ptr sym) (bounds : Indices ix) (named : sym.scalar ix = none)
    (count : s.get .X7 = .ofNat 64 ix.length) (cap : n+1+(args xs).length ≤ 255)
    (enough : budget st xs + 475000 ≤ gas) (used : Consumed zs xs)
    (cont : Next P w shadow r loc lines last dst st zs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (fetch w sym ix)
        (fun e state v => k e state (v,args xs)))
      (Console.cycle .terminal gas (.running none m)) := by
  subst ret
  rw [fetch,named]
  simp only [Action.bind]
  apply lookup ctx pending _ id bounds h count enough
  intro env' i t u g b j top pos width cell _ low
  exact finishRead top cell pos width cap low used cont

end GWBasic.Proofs.Text.Expression.Symbols
