import GWBasic.Proofs.Text.Expression.Symbols.Context
import GWBasic.Proofs.Text.Expression.Calls.Index
import GWBasic.Proofs.Text.Expression.Calls.Punctuation

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Tokens Correction)
open Interactive.Entry (Frame splitGas leading)
open Interactive.Entry.Flow (packed head size)
open Kraken.AArch64 (MachineData MachineState)
open Statement (Fragment)
open Spec (Code spaces Datum Symbol)
open Spec.Session (perform)
open Calls (Space)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d e : MachineData}
  {gas n a i j p last fuel : Nat} {P : Invariant} {r : Fragment} {xs ys zs : Code} {c : Char}
  {cs : List Char} {b : UInt8} {letter : Fin 26} {st : Stack} {v : Datum} {pending : Spec.Pending}
  {k : Success} {sym : Symbol} {ix : List Nat} {ret : Int64} {dim : Bool} {ctx : Context st dst ret}

/-! Start lookup, scan the identifier and enter the saved context before testing for a subscript. -/

def scanCost (cs : List Char) (xs : Code) :=
  18 + leading (packed (after xs))*5 + 5 + 19*(cs.length+1) + 7 + 5

abbrev start (last : Nat) (i : Fin 26) (cs : List Char) (xs : Code) := last - size (source i cs xs)
abbrev following (xs : Code) := spaces (after xs)

theorem prepare (h : Top w env shadow r loc lines last dst st n (source letter cs xs) textpc%L.lookup s m)
    (id : Name r letter cs xs) (mode : s.get .X3 = flag dim)
    (back : CPU.returnPC s .X30 = ret) (gas : Nat) :
    ∃ ctx : Context st dst ret, ∃ g t u, gas ≤ g ∧
      Top w env shadow r loc lines last dst
        (ctx.stack (start last letter cs xs) dim (symbol env letter cs xs) [])
        n (following xs) textpc%L.skipNameSpace_8 t u ∧
      t.get .X3 = flag dim ∧ t.get .X15 = tag (symbol env letter cs xs).kind ∧
      t.get .X20 = .ofNat 64 (name letter cs).length ∧
      Console.cycle .terminal (gas+scanCost cs xs) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let base := gas+18+leading (packed (after xs))*5
  let cost := 19*(cs.length+1)
  have := h.depth
  let c : Context st dst ret := ⟨st.sp-96,s.get .X2,s.get .X28,s.get .X30,by omega,h.stack.native.upper,
    fun j v mem => (h.stack.native.saved j v mem).1,h.machine.rep.safe.link,h.machine.rep.safe.lr,h.link,h.saved.reg,back⟩
  have off := c.offset
  have hi : c.p+96 ≤ 262144 := by rw [off];exact c.upper
  have sp : Space m.data (c.p+96) := by rw [off];exact Space.live h
  obtain ⟨b,hb,sb,kb,stored,eb⟩ := save h.machine sp (by omega) (base+5+cost+7)
  have vars : Variables env s b.data := h.active.saved.variables.keep (fun _ _ _ => rfl)
    (kb.lower _ _ (by decide) (by decide)) (kb.lower _ _ (by decide) (by decide))
  obtain ⟨i,a,d,le,fa,hd,width,kd,ed⟩ := defaultKind hb vars h.cursor (base+5+cost)
  obtain ⟨z,fz,cur,path⟩ := loop (fun ch hc => (id.bytes ch hc).2)
    id.endByte (Control.Reference.keep h.cursor fa)
  obtain ⟨j,rfl⟩ := splitGas i cost
  obtain ⟨l,y,ly,hy,ky,ey⟩ := hd.walk path j
  have first := kd.trans ky
  have sy := sb.keep first
  have old := stored.keep sb hi first
  obtain ⟨q,rfl⟩ := splitGas l 5
  obtain ⟨g,o,v,lg,fo,hv,len,kv,ev⟩ := clamp hy sy old.start h.cursor cur q
  have sv := sy.keep kv
  obtain ⟨a',rfl⟩ := splitGas g (18+leading (packed (after xs))*5)
  obtain ⟨g',t,u,low,ft,last',su,header,ptr,tagged,ku,eu⟩ :=
    stash hv sv (old.keep sy hi kv) hi id (Control.Reference.keep cur fo)
      ((fo.reg _ (by decide)).trans ((fz.reg _ (by decide)).trans width)) len a'
  have fr : Frame s t (.X20::changes) :=
    (((fa.weaken (by decide)).trans (fz.weaken (by decide))).trans
      (fo.weaken (by decide))).trans (ft.weaken (by decide))
  have whole := kb.trans ((Calls.Preserved.upper (first.trans kv)).trans ku)
  rw [off] at whole
  obtain ⟨input,used,_⟩ := suffix id
  have saved := Context.saved (ctx:=c) header rfl rfl rfl h.stack.top h.cursor.ptr mode
  have top := Calls.enter h fr last' su whole (by omega) (by omega) saved 475000 input used ptr
  refine ⟨c,g',t,u,by unfold base at *;omega,Context.indexed top header.first header.second,
    (fr.reg _ (by decide)).trans mode,tagged,(ft.reg _ (by decide)).trans len,?_⟩
  rw [show gas+scanCost cs xs = base+5+cost+7+5 by unfold scanCost base cost;omega,eb,ed,ey,ev,
    ←Nat.add_assoc a',eu]

/-! Keep the first subscript intact while evaluating and storing the optional second subscript. -/

section
variable {ptr : Nat}

theorem free (ctx : Context st dst ret) (ptr : Nat) (dim : Bool) (sym : Symbol)
    (lo : 64 ≤ i) (hi : i + 8 ≤ 96) : Calls.Free (ctx.base ptr dim sym) i := by
  intro j x mem
  change j+8 ≤ ctx.p+i ∨ ctx.p+i+8 ≤ j
  rcases List.mem_append.mp mem with new|old
  · simp only [Context.slots,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at new
    rcases new with h|h|h|h|h|h|h|h <;> omega
  · have := ctx.older _ _ old
    have := ctx.offset
    omega

theorem firstIndex (h : Top w env shadow r loc lines last target (ctx.stack ptr dim sym [])
    n xs textpc%L.indexedName_8 s m) (value : s.get .X17 = .ofNat 64 i) (gas : Nat) :
    ∃ b, Top w env shadow r loc lines last target (ctx.stack ptr dim sym [i]) n xs textpc%L.indexedName_12 s b ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨_,top⟩ := Calls.retrieve h
  have off := ctx.offset
  have hi := ctx.upper
  have spare : Calls.Free (Calls.localWord (ctx.base ptr dim sym) 72 0) 64 := by
    intro j v mem
    rcases List.mem_cons.mp mem with e|prev
    · cases e;exact .inr (Nat.le_refl _)
    · exact free ctx ptr dim sym (i:=64) (by decide) (by decide) _ _ prev
  obtain ⟨b,hb,_,eq⟩ := Calls.remember top 64 .X17 spare
    (show ctx.p+64+8 ≤ 262144 by omega) gas
  rw [value] at hb
  exact ⟨b,hb,eq⟩

theorem swap {x y : Word} (h : Top w env shadow r loc lines last target
    (Calls.localWord (Calls.localWord st i x) j y) n xs pc s m) :
    Top w env shadow r loc lines last target (Calls.localWord (Calls.localWord st j y) i x) n xs pc s m := by
  have b := h.stack.native
  refine ⟨h.ok,h.input,h.source,h.active,h.cursor,h.counter,h.capacity,
    ⟨h.stack.bytes,h.stack.top,h.stack.floor,h.stack.saved,⟨b.lower,b.upper,b.aligned,?_⟩⟩,h.room,h.link,h.depth,h.saved⟩
  intro k v mem
  apply b.saved
  simp only [Calls.localWord,List.mem_cons] at mem ⊢
  exact or_left_comm.mp mem

theorem secondIndex (h : Top w env shadow r loc lines last target (ctx.stack ptr dim sym [i])
    n xs textpc%L.indexedName_32 s m) (value : s.get .X17 = .ofNat 64 j) (gas : Nat) :
    ∃ b, Top w env shadow r loc lines last target (ctx.stack ptr dim sym [i,j]) n xs textpc%L.indexedName_36 s b ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨_,top⟩ := Calls.retrieve (swap h)
  have off := ctx.offset
  have hi := ctx.upper
  have spare : Calls.Free (Calls.localWord (ctx.base ptr dim sym) 64 (.ofNat 64 i)) 72 := by
    intro k v mem
    rcases List.mem_cons.mp mem with e|prev
    · cases e;exact .inl (Nat.le_refl _)
    · exact free ctx ptr dim sym (i:=72) (by decide) (by decide) _ _ prev
  obtain ⟨b,hb,_,eq⟩ := Calls.remember top 72 .X17 spare
    (show ctx.p+72+8 ≤ 262144 by omega) gas
  rw [value] at hb
  exact ⟨b,swap hb,eq⟩

end

/-! The first index is validated before a second expression can produce effects. -/

section
open Spec.Expression (indices closing)

variable {ptr : Nat} {done : Action.Done (List Nat × Code)}

def close (ix : List Nat) (xs : Code) : Spec.Action (List Nat × Code) := do
  return (ix, ← closing xs)

def comma (w : Spec.Workspace) (fuel i : Nat) (xs : Code) : Spec.Action (List Nat × Code) := do
  if let .char ',' :: more := xs then
    let (y, tail) ← Spec.Expression.parse w fuel 0 more
    return ([i, ← y.natural], ← closing tail)
  return ([i], ← closing xs)

theorem one (no : ¬∃ ts, xs = .char ',' :: ts) :
    comma w fuel i xs = close [i] xs := by
  unfold comma
  split
  · exact False.elim (no ⟨_,rfl⟩)
  · rfl

theorem two (valid : Tokens xs) (input : Input r (spaces xs)) :
    perform .terminal (env.state w pending) loc env (comma w fuel i (.char ',' :: args xs)) done =
      perform .terminal (env.state w pending) loc env (Calls.indexAction w fuel (args (spaces xs)))
        (fun e s p => perform .terminal s loc e (close [i,p.1] p.2) done) := by
  simp only [comma,parse_trim w fuel 0 valid input,Calls.indexAction,close,Action.bind,Action.pure]

theorem first (valid : Tokens xs) (input : Input r (spaces xs)) :
    perform .terminal (env.state w pending) loc env (indices w (fuel+1) (args xs)) done =
      perform .terminal (env.state w pending) loc env (Calls.indexAction w fuel (args (spaces xs)))
        (fun e s p => perform .terminal s loc e (comma w fuel p.1 p.2) done) := by
  rw [indices,Calls.indexAction,parse_trim w fuel 0 valid input,Action.bind,Action.bind]
  congr 1
  funext e s arg
  cases arg
  simp only [Action.bind]
  rfl

def Indices (ix : List Nat) := ix.length ≤ 2 ∧ ∀ i ∈ ix, i ≤ 32767

def Result (P : Invariant) (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) {st : Stack} {dst ret : Int64}
    (ctx : Context st dst ret) (ptr : Nat) (dim : Bool) (sym : Symbol) (xs : Code)
    (pending : Spec.Pending) (done : Action.Done (List Nat × Code)) : Prop :=
  ∀ {env ys ix target n s m gas}, ix ≠ [] → Indices ix → Consumed xs ys →
    Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix) n ys textpc%L.selectName s m →
    s.get .X7 = .ofNat 64 ix.length → n+1+(args ys).length ≤ 255 → budget st ys + 475000 ≤ gas →
    Matches (Related P) (done env (env.state w pending) (ix,args ys))
      (Console.cycle .terminal gas (.running none m))

end

/-! A closing parenthesis is required before lookup and must advance past any spaces. -/

open Temps (skipCost)
open Spec.Expression (closing)

variable {ptr : Nat} {done : Action.Done (List Nat × Code)}

verify_text L.nameClosing .. L.nameClosing_8

theorem finish (repair : Correction P) (pending : Spec.Pending) (done : Action.Done (List Nat × Code))
    (nonempty : ix ≠ []) (ok : Indices ix) (used : Consumed zs xs)
    (h : Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix) n xs textpc%L.nameClosing s m)
    (count : s.get .X7 = .ofNat 64 ix.length) (enough : budget st xs + 475002 ≤ gas)
    (cont : Result P w shadow r loc lines last ctx ptr dim sym zs pending done) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (close ix (args xs)) done)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨i,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,fr,_,top,eq⟩ := Calls.check h 41 textpc%L.nameClosing_8
    (textstep%L.nameClosing _) (fun a => textstep%L.nameClosing_4 a) i
  rw [eq]
  by_cases endArg : head xs = 41
  case neg =>
    rw [ite_eq_right endArg] at top
    have no : ¬∃ ts, args xs = .char ')' :: ts := mt (h.input.toTail.toTokens.begins 41).mpr endArg
    rw [close,closing]
    · exact top.active.syntaxError repair pending (by unfold budget at enough;omega)
    · exact fun ts e => no ⟨ts,e⟩
  rw [ite_eq_left endArg] at top
  obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ')' :: ts := Control.Path.symbol h.input.toTail.toTokens endArg
  obtain ⟨_,paren,start⟩ := h.input.punct (by decide)
  have pay := Calls.price st h.input paren
  obtain ⟨j,rfl⟩ := splitGas i (skipCost ts)
  obtain ⟨a,b,fa,_,ready,step⟩ := Calls.advance top (by decide)
    (next:=textpc%L.selectName) (textstep%L.nameClosing_8 _) j
  rw [step,start,close,closing,←trimmed h.input.toTail.toTokens.tail]
  exact cont nonempty ok (used.trans paren) ready ((fa.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans count))
    (by have := h.capacity;have := paren.shorter;omega) (by omega)

end GWBasic.Proofs.Text.Expression.Symbols
