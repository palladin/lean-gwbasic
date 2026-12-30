import GWBasic.Proofs.Text.Expression.Symbols.Context

/-! Start lookup, scan the identifier and enter the saved context before testing for a subscript. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces split_cons space_free size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Token spaces Datum Symbol NumericType wordChar)
open Spec.Session (perform)
open Record (unpack)
open Screen (Aligned)
open Temps (At Count Kept Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas need n a i j p last fuel : Nat} {P : Invariant} {r : Fragment}
  {xs ys zs : Code} {c : Char} {cs ds : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {v : Datum} {pending : Spec.Pending} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat}

open Interactive.Entry (compared compared_ge compared_eq get_compared read_put)
open Control.Path (nextRegs)
variable {bs : List UInt8}

open Calls (Space Slot Link SavedSlots)
variable {ret : Int64} {dim : Bool}

open Interactive.Entry (leading)
variable {ctx : Context st dst ret}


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

end GWBasic.Proofs.Text.Expression.Symbols
