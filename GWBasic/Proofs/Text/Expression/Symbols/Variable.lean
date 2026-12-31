import GWBasic.Proofs.Text.Expression.Symbols.Resolve
import GWBasic.Proofs.Text.Expression.First

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Correction)
open Interactive.Entry (Frame get_put splitGas leading)
open Interactive.Entry.Flow (packed head size)
open Kraken.AArch64 (MachineState)
open Statement (Fragment)
open Spec (Code Symbol)
open Spec.Session (perform)
open Temps (Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst target : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas n a i j last fuel : Nat}
  {P : Invariant} {r : Fragment} {xs ys zs : Code} {cs : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {pending : Spec.Pending} {k : Success} {sym : Symbol} {ix : List Nat} {ret : Int64}
  {dim : Bool} {ctx : Context st dst ret} {ptr : Nat}

/-! Dispatch to a subscripted lookup, a named scalar or the fixed numeric bank. -/

theorem choose (repair : Correction P) (lookup : Resolve P) (sub : ∀ i ≤ fuel, Parse P i)
    (h : Top w env shadow r loc lines last target (ctx.stack ptr false sym [])
      n xs textpc%L.skipNameSpace_8 s m)
    (back : ret = textpc%L.readVariable_4)
    (id : Label r last ptr sym) (mode : s.get .X3 = 0)
    (width : s.get .X15 = tag sym.kind) (len : s.get .X20 = .ofNat 64 sym.name.length)
    (cap : n+1+(args xs).length ≤ 255) (used : Consumed zs xs)
    (depth : 4*(args zs).length ≤ fuel) (enough : budget st xs + 475008 ≤ gas)
    (cont : Next P w shadow r loc lines last dst st zs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (value w fuel sym (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 3
  obtain ⟨t,u,fr,top,zero,eq⟩ := bracket h j
  rw [eq]
  by_cases paren : head xs = 40
  · rw [ite_eq_left paren] at top
    obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char '(' :: ts := Control.Path.symbol h.input.toTail.toTokens paren
    obtain ⟨_,_,hi⟩ := h.input.punct (by decide)
    have := used.shorter
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [hi,subscript]
      apply indexed repair (sub fuel (by omega)) pending _ used top (by omega) (by omega)
      intro env' ys ix target' n' s' m' g nonempty bounds consumed selected count room low
      have named : sym.scalar ix = none := by
        cases ix with
        | nil => exact False.elim (nonempty rfl)
        | cons => rfl
      exact fetchNamed lookup selected back id bounds named count room low consumed cont
  rw [ite_eq_right paren] at top
  have no : ¬∃ ts, args xs = .char '(' :: ts := mt (h.input.toTail.toTokens.begins 40).mpr paren
  rw [plain no]
  obtain ⟨l,rfl⟩ := splitGas j 5
  obtain ⟨q,fq,path⟩ := scalarGate (dim:=false) (sym:=sym) ((fr.reg _ (by decide)).trans mode)
    ((fr.reg _ (by decide)).trans width) ((fr.reg _ (by decide)).trans len) id.small.2
  obtain ⟨g,b,le,hb,kb,eb⟩ := top.machine.walk path l
  have ready := top.move fq hb kb
  rw [eb]
  by_cases scalar : (sym.scalar []).isSome
  · rw [scalarPC,ite_eq_right (by decide),ite_eq_left scalar] at ready
    exact readBank ready back id scalar ((fq.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans width))
      cap (by omega) used cont
  rw [scalarPC,ite_eq_right (by decide),ite_eq_right scalar] at ready
  exact fetchNamed lookup ready back id (by simp [Indices]) (by simpa using scalar)
    ((fq.reg _ (by decide)).trans zero) cap (by omega) used cont

/-! Reading a variable reduces to resolving the bindings in the workspace. -/

def Variable (P : Invariant) : Prop :=
  ∀ {w shadow env r loc lines last dst st n xs s m gas fuel} (pending : Spec.Pending) (k : Success),
    (∀ i ≤ fuel, Parse P i) →
    Top w env shadow r loc lines last dst st n xs textpc%L.readVariable s m →
    Init s → Primary.kind (head xs) = .variable →
    4 * (args xs).length ≤ fuel → budget st xs ≤ gas →
    Next P w shadow r loc lines last dst st xs pending k →
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.primary w (fuel+1) (args xs)) k)
      (Console.cycle .terminal gas (.running none m))

verify_text L.named .. L.named

theorem pay (st : Stack) (h : Input r (source letter cs xs)) (id : Name r letter cs xs) :
    budget st (following xs) + 475008 + scanCost cs xs + 2 ≤ budget st (source letter cs xs) := by
  obtain ⟨_,used,_,le⟩ := suffix id
  have short := used.shorter
  have bytes := used.bytes
  have less := id.used.bytes
  have bound := h.bytes
  have len := h.length
  rw [id.split] at len
  simp only [source,text,spelling,List.length_append,List.length_map,List.length_cons] at len
  have small : leading (packed (after xs)) ≤ size (after xs) := Interactive.Entry.leading_le _
  unfold budget scanCost following
  omega

theorem variableRead (repair : Correction P) (lookup : Resolve P) : Variable P := by
  intro w shadow env r loc lines last dst st n xs s m gas fuel pending k sub h init kind depth enough cont
  have alpha : Defaults.alpha (head xs) :=
    (by decide +kernel : ∀ b : UInt8, Primary.kind b = .variable → Defaults.alpha b) _ kind
  obtain ⟨letter,cs,xs,rfl,id⟩ := scan h.input alpha
  have price := pay st h.input id
  have used := (suffix id).2.1
  have lbl := label (env:=env) h.input id h.cursor.size
  obtain ⟨j,rfl⟩ := splitGas gas (scanCost cs xs+2)
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.readVariable _) (j+scanCost cs xs+1)
  obtain ⟨a,ha,ka,ea⟩ := hb.step (textstep%L.named _) (j+scanCost cs xs)
  let t := (s.put .X30 textpc%L.readVariable_4).put .X3 0
  have fr : Frame s t [.X3,.X30] := (Frame.refl.put (by decide)).put (by decide)
  have top := h.move fr ha (kb.trans ka)
  obtain ⟨ctx,g,z,u,le,ready,mode,width,len,eq⟩ := prepare top id (dim:=false)
    (ret:=textpc%L.readVariable_4) (by simp [t,get_put,flag]) (by simp [t,CPU.returnPC,get_put];rfl) j
  rw [primary id,←Nat.add_assoc j,eb,ea,eq]
  exact choose repair lookup sub ready rfl lbl mode width len
    (by have := h.capacity;have := used.shorter;unfold following;omega) used depth (by omega) cont

end GWBasic.Proofs.Text.Expression.Symbols
