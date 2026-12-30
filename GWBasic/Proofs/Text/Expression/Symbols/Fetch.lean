import GWBasic.Proofs.Text.Expression.Symbols.Return
import GWBasic.Proofs.Text.Expression.Symbols.ReadString

/-! Complete a variable read after lookup has returned an address and type. -/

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

open Temps (skipCost)
open Spec.Expression (indices closing)
variable {ptr : Nat} {done : Action.Done (List Nat × Code)}

open Spec.Action (fetch resolve)
variable {action : Action.Done Datum}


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

end GWBasic.Proofs.Text.Expression.Symbols
