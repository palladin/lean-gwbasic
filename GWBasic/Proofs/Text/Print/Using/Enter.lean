import GWBasic.Proofs.Text.Print.Using.Allocate
import GWBasic.Proofs.Text.Print.Using.Values

/-! Use the saved pattern on all remaining expressions. The first call is mandatory even if there are no tokens after the semicolon. -/

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas encoded Scratch)
open Control.Path (exec more)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width len : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg} {cs ds : List Char} {c : Char}
  {v : Spec.Value} {neg : Bool} {d e : MachineData} {p q : Word}
open Entry (Writes get_write)
open Expression.Builtin.Str (fixed)
variable {z : Nat} {a : CPU.State}
open Expression.Calls (Space Slot)
open Spec.Text (Field)
variable {fmt : Field}

open ImageIndex (opcode codeSize)
variable {pat : Pattern} {off cols col : Nat} {str : String}

open Entry.Flow (head packed size)
open Entry.Store.Extended (CodeOK)
open Entry.Packed (Holds)
open Statement (Fragment Cursor)
open Expression (Stack args rest budget Input Success Top Consumed)
open Expression.Temps (Kept Count skipCost)
open Spec (Code Datum)
open Spec.Session (perform lift)
open Evaluation (Focus)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {stop : Nat} {xs ys raw tail : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}

variable {mask : String} {ls : List Char}

open Expression (address StringAt)


theorem enterValues (h : View w env shadow r loc lines stop n (.char ';'::xs) textpc%L.maskEnd_24 s m)
    (res : Resident pat n m.data) (enough : cost (.char ';'::xs) ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (repeatField w env.width pat.fmt (args xs))
      (Evaluation.resume loc lines (rest (.char ';'::xs))))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨input,used,_⟩ := h.input.punct (by decide)
  have := paid used
  have := Evaluation.skipNext h.input.toTail
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost xs)
  obtain ⟨t,u,ku,last,eq⟩ := h.advance input used (dst:=textpc%L.usingItem) (textstep%L.maskEnd_24 _) j
  rw [eq,repeatField,←Expression.trimmed h.input.toTail.toTokens.tail,←used.next]
  apply valuesCorrect _ last (res.keep ku) _ pending (by omega)
  rw [List.length_range']
  have := used.shorter
  rw [(h.input.punct (by decide)).2.2,List.length_cons] at this
  omega

theorem parse (h : Focus w env shadow r loc lines stop n (.char ';'::xs) textpc%L.usingCommand_28 s m)
    (slot : StringAt m.data p mask) (old : p.toNat < n) (ptr : s.get .X17 = address p)
    (size : s.get .X3 = .ofNat 64 mask.length) (enough : cost (.char ';'::xs) + 6000 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (Spec.Text.field mask)
      (fun e st fmt => perform .terminal st loc e (repeatField w env.width fmt (args xs))
        (Evaluation.resume loc lines (rest (.char ';'::xs)))))
      (Console.cycle .terminal gas (.running none m)) := by
  have := slot.short
  have := Print.base (xs:=.char ';'::xs)
  obtain ⟨j,rfl⟩ := splitGas gas 5
  obtain ⟨a,b,ha,res,saved,origin,initial,win,eb⟩ := saveBase h slot ptr size j
  have := win.short
  obtain ⟨l,rfl⟩ := splitGas j (7*mask.toList.length+2)
  obtain ⟨g,c,d,lo,fc,hc,buf,pos,kd,ed⟩ := margin ha.machine win l
  have ready := ha.move fc hc kd
  rw [eb,ed,parseMask]
  rcases found mask.toList with missed | ⟨cs,hit⟩
  · rw [ite_eq_left missed] at ready ⊢
    exact ready.active.fail Control.Repair.correction .illegal pending (by omega)
  have valid : atField mask.toList ≠ [] := by rw [hit];simp
  rw [ite_eq_right valid] at ready ⊢
  obtain ⟨i,rfl⟩ := splitGas g 4095
  rw [initial] at pos
  obtain ⟨z,t,u,low,last,both,wide,frac,eu⟩ := parseRun ready (res.keep kd)
    (saved.keep (by decide) kd (by decide)) ((fc.reg _ (by decide)).trans origin) pos buf hit i
  rw [eu]
  by_cases ok : fieldWidth (atField mask.toList) ≤ 24
  · rw [ite_eq_left ok] at last ⊢
    obtain ⟨y,rfl⟩ := splitGas z 1
    obtain ⟨v,start,pat,ev⟩ := storeFormat last both old ok wide frac y
    rw [ev]
    have run := enterValues (pending:=pending) (P:=P) (gas:=y) start pat (by omega)
    rw [show (pattern p mask ok).fmt = formatOf mask.toList from rfl] at run
    exact run
  rw [ite_eq_right ok] at last ⊢
  exact last.active.fail Control.Repair.correction .illegal pending (by omega)

end GWBasic.Proofs.Text.Print.Using
