import GWBasic.Proofs.Text.Expression.Next
import GWBasic.Proofs.Text.Expression.Consume
import GWBasic.Proofs.Text.Listing.Read

/-! Correctness of the INKEY$ primary at any expression depth.
Only the caller knows how to use a value or unwind its stack on error. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}

open Temps
open Spec.Session (perform lift)
open Control.Path (nextRegs)

abbrev keyRegs : List XReg := nextRegs ++ Temps.keyRegs

def KeyContinuation (P : Invariant) (w : Spec.Workspace) (env : Runtime)
    (pending : Spec.Pending) (_loc : Option Nat) (r : Fragment) (last n gas : Nat) (xs : Code)
    (s : CPU.State) (m : MachineState) (k : Success) : Prop :=
  ∀ {ys t u g} (v : Option UInt8), Input r ys → Consumed xs ys →
    Frame s t keyRegs → At (n+1) textpc%L.atomReady t u →
    Kept n m.data u.data → Cursor last (packed ys) t → Returned t u.data (.str (keyText v)) →
    (t.get .X17).toNat = n → gas + 5*size ys ≤ g →
    Matches (Related P) (k env (env.state w pending) (.str (keyText v),args ys))
      (Console.cycle .terminal g (.running none u))

def KeyError (P : Invariant) (w : Spec.Workspace) (env : Runtime)
    (pending : Spec.Pending) (loc : Option Nat) (n gas : Nat) (s : CPU.State) (m : MachineState) : Prop :=
  ∀ {t u g}, Frame s t nextRegs → At n textpc%L.syntax t u → CPU.PreservesUpper m.data u.data →
    gas ≤ g → Matches (Related P) (lift env (Spec.report .terminal (env.state w pending) loc .syntaxError))
      (Console.cycle .terminal g (.running none u))

theorem keyPrimary {fuel : Nat} (pending : Spec.Pending) (k : Success)
    (h : At n textpc%L.keyFunction s m) (small : n < 256)
    (slot : Mem.loadBytes m.data.dmem 65936 8 = some ((262144 : Word).toBytes 8))
    (input : Input r (key :: xs)) (cur : Cursor last (packed (key :: xs)) s)
    (enough : need + 38 + 5*size xs ≤ gas)
    (err : KeyError P w env pending loc n need s m)
    (cont : KeyContinuation P w env pending loc r last n need (key :: xs) s m k) :
    Matches (Related P)
      (perform .terminal (env.state w pending) loc env
        (Spec.Expression.primary w (fuel+1) (args (key :: xs))) k)
      (Console.cycle .terminal gas (.running none m)) := by
  have valid := input.toTail.toTokens
  obtain ⟨mid,less⟩ := input.afterKey
  have src : skipCost xs + 5*size (spaces xs) = 7 + 5*size xs := by
    have := valid.tail.length
    unfold skipCost;omega
  obtain ⟨g,rfl⟩ := splitGas gas (2+skipCost xs)
  obtain ⟨t,u,fr,atDollar,here,upper,path⟩ := h.prefix valid.tail cur g
  rw [keySpec valid input.aligned,←Nat.add_assoc,path]
  by_cases yes : head (spaces xs) = 36
  · rw [ite_eq_left yes] at atDollar
    obtain ⟨ys,e⟩ := Control.Path.symbol mid.toTail.toTokens yes
    change spaces xs = .char '$' :: ys at e
    rw [e] at mid here less src ⊢
    obtain ⟨tail,used,eq⟩ := mid.punct (by decide)
    have tokens := mid.toTail.toTokens.tail
    have sizeEq : size (.char '$' :: ys) = size ys + 1 := rfl
    have pay : skipCost ys + 5*size (spaces ys) = 7+5*size ys := by
      have := tokens.length
      unfold skipCost;omega
    obtain ⟨v,rfl⟩ := splitGas g (22+skipCost ys)
    obtain ⟨f,b,keep,poll,after,high,same⟩ := atDollar.next (b := 36)
      (dst := textpc%L.keyFunction_16) tokens here (textstep%L.keyFunction_12 t) (v+22)
    have up := upper.trans high
    obtain ⟨answers,request,closed,success⟩ := Temps.poll poll small
      ((up.memory _ _ (by decide) (by decide)).trans slot) v
    rw [eq,keyPoll,←Nat.add_assoc,same,request]
    have resume (r' : Option UInt8) :
        Matches (Related P) (k env (env.state w pending) (.str (keyText r'),spaces (args ys)))
          (answers (Temps.reply r')) := by
      obtain ⟨z,d,preserve,done,value,kept,run⟩ := success r'
      rw [run,←trimmed tokens]
      have regs : Frame s z keyRegs :=
        ((fr.trans keep).weaken (by decide)).trans (preserve.weaken (by decide))
      exact cont r' tail (less.trans used) regs done ((Kept.upper up).trans kept)
        (Control.Reference.keep after preserve) (value.returned small)
        (by rw [value.idx,BitVec.toNat_ofNat];omega) (by omega)
    apply Matches.request
    intro reply
    cases reply with
    | closed => rw [closed];exact .close
    | idle => exact resume none
    | byte x => exact resume (some x)
  · rw [ite_eq_right yes] at atDollar
    have no : ∀ ys, args (spaces xs) ≠ .char '$' :: ys :=
      fun ys eq => yes ((mid.toTail.toTokens.begins 36).mpr ⟨ys,eq⟩)
    rw [keySyntax k no]
    exact err fr atDollar upper (by omega)


end GWBasic.Proofs.Text.Expression
