import GWBasic.Proofs.Text.Conditional.Nesting
import GWBasic.Proofs.Text.Conditional.Arm
import GWBasic.Proofs.Text.Control.NextChar
import GWBasic.Proofs.Text.Expression.Length

/-! Scanning an unselected arm finds the matching ELSE at depth zero or reaches the end of the line. -/

namespace GWBasic.Proofs.Text.Conditional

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

open Control (Active Live SourceAt Tail Tokens)
open Expression (Input)
open Control.Path (exec more)
open Statement (Rest)
variable {i n : Nat} {b : UInt8} {r : Fragment} {pending : Spec.Pending}
open Interactive.Entry (compared_eq)
open Interactive.Entry.Store.Extended (CodeOK)
open Spec.Parser (skipSeparators)
open Spec (Token Keyword Value)
open Screen (Aligned)
open Interactive.Entry.Flow (space_free reference_none)
open Interactive.Entry.Packed (Holds)
open Spec.Session (lift)
open Interactive.Entry (get_compared)
open Interactive.Entry.Flow (head_cons Shape ContextMode)
open Interactive.Entry.Store.Extended (width tag tag_ok)
open Expression (extendStep)
open Expression renaming Path → Steps
variable {x : Token} {q : ContextMode} {c : Char}
variable {value : Value} {key : Keyword}
open Interactive.Entry.Flow.Conditional (depth found alternative_cons depth_le)

open Control.Path (reach callNext)

theorem alternative (a : Tokens (x::xs)) (n : Nat) :
    Spec.alternative n (unpack (x::xs)) =
      if found n x then unpack (spaces xs) else Spec.alternative (depth n x) (unpack xs) := by
  cases x with
  | char c =>
    have plain : ∀ t ∈ Record.expandByte c, ∃ d, t = .char d := by
      have all : ∀ b : UInt8, ∀ t ∈ Record.expandByte (Char.ofNat b.toNat),
          (match t with | .char _ => true | _ => false) = true := by decide +kernel
      specialize all c.toNat.toUInt8
      rw [Statement.char_code a.ok] at all
      intro t m
      specialize all _ m
      cases t <;> first | contradiction | exact ⟨_,rfl⟩
    change Spec.alternative n (Record.expandByte c ++ unpack xs) = _
    rw [ite_eq_right (by simp [found] : ¬found n (.char c))]
    generalize Record.expandByte c = ts at plain ⊢
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      obtain ⟨d,rfl⟩ := plain t (by simp)
      rw [List.cons_append,alternative_cons]
      exact ih (fun u m => plain u (by simp [m]))
  | keyword k =>
    change Spec.alternative n (.keyword k :: unpack xs) = _
    rw [alternative_cons,a.tail.source]
  | _ => exact alternative_cons _ _ _

theorem skipped (a : Tokens (x::xs)) (cur : Cursor stop (packed (x::xs)) s) :
    ∃ t, Steps 13 textpc%L.skipArm s textpc%L.findElse t ∧
      Frame s t Control.Stack.scanRegs ∧ Cursor stop (packed xs) t := by
  obtain ⟨t,path,fr,last⟩ := Control.Stack.skipToken a.ok cur textpc%L.skipArm_4
  exact ⟨t,((Expression.Path.step (textstep%L.skipArm s)).add path).add
      (.step (textstep%L.skipArm_4 t)),fr,last⟩

theorem findElse (a : Tokens xs) (suf : List.IsSuffix xs r.encoded.body)
    (src : SourceAt w shadow r s loc lines stop)
    (h : Active w env shadow loc lines textpc%L.findElse s m)
    (cur : Cursor stop (packed xs) s) (count : s.get .X6 = .ofNat 64 n)
    (small : n+xs.length ≤ 65535) (pending : Spec.Pending) (enough : 1620000+23*xs.length ≤ gas) :
    Matches (Related P) (lift env (Spec.takeArm .terminal (env.state w pending)
        ⟨loc,[],lines⟩ (Spec.alternative n (unpack xs))))
      (Console.cycle .terminal gas (.running none m)) := by
  induction xs generalizing s m n gas with
  | nil =>
    have path := steps% L.findElse .. L.findElse_4 from s
    rw [ite_eq_left (by rw [compared_eq,beq_iff_eq];exact cur.head)] at path
    obtain ⟨k,le,steps⟩ := path
    obtain ⟨j,rfl⟩ := splitGas gas (0+k)
    have fr : Frame s (compared s .X1 0) [] := Frame.refl.cmp
    obtain ⟨u,last,run⟩ := reach h fr (steps 0) j
    rw [run]
    have input : Input r [] := ⟨⟨a,suf,trivial⟩,⟨0,false,[],by simp [Interactive.Entry.Store.Text],rfl⟩,by simp⟩
    have empty : Spec.alternative n (unpack []) = [] := by cases n <;> rfl
    rw [empty]
    exact inlineArm input (src.keep fr) last (cur.keep fr) pending (by omega)
  | cons x xs ih =>
    rw [List.length_cons] at small enough
    obtain ⟨t,⟨k,le,steps⟩,fr,num⟩ := nesting a cur count (by omega)
    obtain ⟨j,rfl⟩ := splitGas gas (0+k)
    obtain ⟨u,last,run⟩ := reach h fr (steps 0) j
    have next := Control.Reference.keep cur fr
    rw [run,alternative a]
    by_cases hit : found n x
    · rw [ite_eq_left hit] at last ⊢
      obtain ⟨rfl,rfl⟩ := hit
      have input := afterKey suf a
      change Cursor stop (keywordByte .otherwise :: packed xs) t at next
      have lead := Interactive.Entry.leading_le (packed xs)
      have bound : size xs ≤ 1275 := by
        obtain ⟨pre,split⟩ := suf.trans r.suffix
        have all := Statement.code_bound r.origin
        rw [Statement.code,←split,List.flatMap_append,List.flatMap_cons,
          List.length_append,List.length_append] at all
        unfold size packed;omega
      obtain ⟨g,b,z,lo,arm,fb,after,step⟩ := callNext last next
        (dst:=textpc%L.selectedArm) (textstep%L.elseArm _) (gas:=j) (need:=1600000)
        (by change (packed xs).length ≤ 1275 at bound;omega)
      rw [a.tail.bytes] at after
      rw [step]
      exact takeArm input ((src.keep fr).keep fb) arm after pending lo
    rw [ite_eq_right hit] at last ⊢
    obtain ⟨v,⟨i,lt,path⟩,fv,tail⟩ := skipped a next
    obtain ⟨g,rfl⟩ := splitGas j (0+i)
    obtain ⟨b,active,eq⟩ := reach last fv (path 0) g
    rw [eq]
    exact ih a.tail ((List.suffix_cons _ _).trans suf) ((src.keep fr).keep fv) active tail
      ((fv.reg _ (by decide)).trans num) (by have := depth_le n x;omega) (by omega)

end GWBasic.Proofs.Text.Conditional
