import GWBasic.Proofs.Text.Frames.ScanModes

/-! Every GOSUB suffix reaches saveSub at precisely the return point chosen by the source parser. -/

namespace GWBasic.Proofs.Text.Control.Stack

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas encoded read_put compared compared_ge leading)
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Fragment handler body normalized delimiter)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat}
  {xs ys : Code} {pc dst : Int64} {P : Invariant}

open Interactive.Entry (Writes)
open Interactive.Entry.Flow.Stack (base count word savedBytes Retains)
open Control.Path (exec more)
open Statement (Rest)
variable {fs : List Spec.Frame} {i j n a cost : Nat} {b : UInt8} {bs : List UInt8}
  {rs : List XReg} {p : Spec.Cursor} {r : Fragment} {v : CPU.State}
variable {f : Spec.Frame} {pending : Spec.Pending}
open Interactive.Entry (compared_eq)
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Flow (mode)
open Interactive.Entry.Flow renaming address → positionOf
variable {row : Nat}
open Spec (Token)
open Interactive.Entry (get_compared)
open Interactive.Entry.Flow (head_cons Shape ContextMode)
open Interactive.Entry.Store.Extended (width tag tag_ok)
open Expression (extendStep)
open Expression renaming Path → Steps
variable {x : Token} {q : ContextMode} {c : Char}
open Spec.Parser (returnPoint)
open Screen (Aligned)
open Expression.Literal (Span text quote ending)
open Interactive.Entry.Flow.Lexical (field)

theorem scan (a : Tokens xs) (suf : List.IsSuffix xs r.encoded.body)
    (h : Track q xs) (cur : Cursor stop (packed xs) s) :
    ∃ t ys, Steps (13+26*xs.length) (scanPC q) s textpc%L.saveSub t ∧
      Frame s t scanRegs ∧ Cursor stop (packed ys) t ∧ Rest r ys (resumeAt q (unpack xs)) := by
  induction xs generalizing q s with
  | nil =>
    obtain ⟨t,path,fr,last⟩ := decode q cur
    rw [nextPC.eq_def,ite_eq_left (show head [] = 0 by rfl)] at path
    rw [show resumeAt q (unpack []) = [] by cases q <;> rfl]
    exact ⟨t,[],path,fr.weaken (by decide),last,suf,trivial,rfl,
      .inl ⟨0,false,[],by intro c m;contradiction,rfl⟩,.inl rfl⟩
  | cons x xs ih =>
    rw [List.length_cons]
    obtain ⟨u,first,fr,next⟩ := decode q cur
    rcases transition a suf h with ⟨exit,rest⟩ | ⟨k,go,mode',eq⟩
    · rw [exit] at first
      exact ⟨u,_,first.extend (by omega),fr.weaken (by decide),next,rest⟩
    rw [go] at first
    obtain ⟨v,second,keep,after⟩ := skip k a.ok next
    obtain ⟨t,ys,path,ft,last,rest⟩ := ih a.tail ((List.suffix_cons _ _).trans suf) mode' after
    rw [eq]
    exact ⟨t,ys,((first.add second).add path).extend (by omega),
      ((fr.weaken (by decide)).trans keep).trans ft,last,rest⟩

theorem suffix (h : Active w env shadow loc lines textpc%L.subSuffix s m)
    (a : Tokens xs) (suf : List.IsSuffix xs r.encoded.body) (ready : Loose xs)
    (cur : Cursor stop (packed xs) s) (enough : need+13+26*xs.length ≤ gas) :
    ∃ g t u ys, need ≤ g ∧ Active w env shadow loc lines textpc%L.saveSub t u ∧
      Frame s t scanRegs ∧ Cursor stop (packed ys) t ∧ Rest r ys (returnPoint false false (unpack xs)) ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨t,ys,⟨k,le,steps⟩,fr,last,rest⟩ := scan (q:=.code) a suf ready cur
  obtain ⟨g,rfl⟩ := splitGas gas (0+k)
  obtain ⟨u,atSave,run⟩ := Path.reach h fr (steps 0) g
  exact ⟨g,t,u,ys,by omega,atSave,fr,last,rest,run⟩

end GWBasic.Proofs.Text.Control.Stack
