import GWBasic.Proofs.Text.Conditional.Search
import GWBasic.Proofs.Text.Statement.Data
import GWBasic.Proofs.Interactive.Addition.Result

/-! The same mantissa test distinguishes zero for integers, singles and doubles. -/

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

verify_text L.ifCmd .. L.condition_8

theorem isZero (val : Holds s value) : s.get .X17 = 0 ↔ value.isZero = true := by
  rw [Interactive.Entry.Arithmetic.eqZero]
  have mag := val.2
  cases value with
  | integer z =>
    rw [mag.2,Value.isZero,beq_iff_eq,Int.natAbs_eq_zero]
  | single f | double f => rw [Interactive.Entry.Packed.Number.mantissa mag]; simp [Value.isZero,Spec.MBF.magnitude]

theorem condition (a : Input r xs) (src : SourceAt w shadow r s loc lines stop)
    (h : Active w env shadow loc lines textpc%L.condition s m)
    (cur : Cursor stop (packed xs) s) (val : Holds s value)
    (pending : Spec.Pending) (enough : 1700000 ≤ gas) :
    Matches (Related P) (lift env (Spec.takeArm .terminal (env.state w pending)
        ⟨loc,[],lines⟩ (if value.isZero then Spec.alternative 0 (unpack xs) else unpack xs)))
      (Console.cycle .terminal gas (.running none m)) := by
  have cmp : Frame s (compared s .X17 0) [] := Frame.refl.cmp
  have test : (compared s .X17 0).equal = true ↔ value.isZero = true := by
    rw [compared_eq,beq_iff_eq,isZero val]
  have path := steps% L.condition .. L.condition_4 from s
  by_cases zero : value.isZero = true
  · rw [ite_eq_right (by simp; exact test.mpr zero)] at path
    have fr : Frame s ((compared s .X17 0).put .X6 0) [.X6] := (cmp.weaken (by decide)).put (by decide)
    obtain ⟨k,le,code⟩ := extendStep path (textstep%L.condition_8 _)
    obtain ⟨j,rfl⟩ := splitGas gas (0+k)
    obtain ⟨u,last,run⟩ := Control.Path.reach h fr (code 0) j
    rw [ite_eq_left zero,run]
    have len : xs.length ≤ 1275 := Nat.le_trans (Statement.Data.tokens_le xs) a.bytes
    exact findElse a.toTail.toTokens a.suffix (src.keep fr) last (Control.Reference.keep cur fr)
      (n:=0) (by simp [get_put]) (by omega) pending (by omega)
  rw [ite_eq_left (by simp; exact Bool.eq_false_iff.mpr (mt test.mp zero))] at path
  obtain ⟨k,le,code⟩ := path
  obtain ⟨j,rfl⟩ := splitGas gas (0+k)
  obtain ⟨u,last,run⟩ := Control.Path.reach h cmp (code 0) j
  rw [ite_eq_right zero,run]
  exact takeArm a (src.keep cmp) last (cur.keep cmp) pending (by omega)

end GWBasic.Proofs.Text.Conditional
