import GWBasic.Proofs.Text.Scalar.Read

/-! Call the linked scalar routine and retain the untouched registers. Commas and equals signs delimit a one-letter target, even at the edge of a longer name. -/

namespace GWBasic.Proofs.Text.Scalar

open Core AArch64 Interactive
open Control (Active Live Tokens Tail SourceAt)
open Interactive.Entry (Frame located get_put compared compared_eq get_compared splitGas leading)
open Interactive.Entry.Flow (packed head size splitArgs space_free)
open Interactive.Entry.Flow.Assignment (name)
open Kraken.AArch64 (MachineState XReg)
open Spec (Code Token spaces NumericType)
open Statement (Fragment Cursor)
open Expression (Input args rest Consumed)
open Defaults (alpha letter)
open Screen (Edge)
variable {xs ys zs : Code} {r : Fragment} {i : Fin 26} {kind : NumericType} {b : UInt8}
open Expression (Path PointerAt extendStep)
open Control.Path (exec more)
variable {s t : CPU.State} {pc dst : Int64} {gas last : Nat} {bs : List UInt8}
open Entry.Flow.Expression.Scalar (suffix)
open Entry.Packed (width)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat}
  {lines : List Spec.Line} {m u : MachineState} {need : Nat}

theorem Parsed.endOfStatement (h : Parsed r xs ys i kind) (done : Statement.delimiter (head ys)) :
    Screen.Aligned ys := by
  rcases h.edge with ok | ⟨c,cs,rfl,word⟩
  · exact ok
  have no : ∀ b : UInt8, Statement.delimiter b → ¬Spec.wordChar (Char.ofNat b.toNat) := by decide +kernel
  have bad := no c.toNat.toUInt8 done
  rw [Statement.char_code h.tail.ok] at bad
  exact False.elim (bad word)

theorem Parsed.punct {c : Char} (h : Parsed r xs (.char c :: ys) i kind)
    (test : Screen.punctuation c) :
    Input r (spaces ys) ∧ Consumed (.char c :: ys) (spaces ys) ∧
      args (.char c :: ys) = .char c :: args ys := by
  have a := h.edge.punct test
  obtain ⟨small,col,com,qt⟩ := (by decide +kernel : ∀ d ∈ "+-*/\\^=<>(),;$%#!".toList,
    d.toNat ≤ 126 ∧ d ≠ ':' ∧ d ≠ '\'' ∧ d ≠ '"') c (List.contains_iff_mem.mp test)
  have read := Defaults.consumed h.tail small col com qt
  have eq : args (.char c :: ys) = .char c :: args ys := read.high
  have rest' : rest ys = rest (.char c :: ys) :=
    (Expression.sameRest read.tail.toTokens).symm.trans read.next.symm
  exact ⟨⟨read.tail.spaced,a.spaces,space_free _⟩,
    Expression.consumedChar h.tail.toTokens (by rw [eq];simp) rest'
      (by rw [eq];simp [Record.unpackToken,Record.expandByte,small]),eq⟩

theorem call (h : Active w env shadow loc lines pc s m) (input : Input r xs)
    (cur : Cursor last (packed xs) s) (yes : alpha (head xs))
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.scalar
      (s.put .X30 dst.toUInt64.toBitVec))) (enough : need+25+5*size xs ≤ gas)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g t u ys i kind, need+5*size ys ≤ g ∧ Active w env shadow loc lines dst t u ∧
      Frame s t regs ∧ Cursor last (packed ys) t ∧ Parsed r xs ys i kind ∧
      t.get .X19 = .ofNat 64 (slot i kind) ∧ t.get .X15 = width kind ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨n,t,ys,i,kind,le,fr,ptr,parsed,pos,w,path⟩ := read input cur yes bl plain
  obtain ⟨g,rfl⟩ := splitGas gas n
  obtain ⟨u,last,eq⟩ := Control.Path.reach h fr path g
  exact ⟨g,t,u,ys,i,kind,by omega,last,fr,ptr,parsed,pos,w,eq⟩

theorem badName (h : Active w env shadow loc lines pc s m) (cur : Cursor last (packed xs) s)
    (bad : ¬ alpha (head xs)) (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.scalar
      (s.put .X30 dst.toUInt64.toBitVec))) (enough : need+5 ≤ gas)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g t u, need ≤ g ∧ Active w env shadow loc lines textpc%L.syntax t u ∧ Frame s t regs ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨t,fr,k,le,path⟩ := reject cur bad bl plain
  obtain ⟨g,rfl⟩ := splitGas gas k
  obtain ⟨u,last,eq⟩ := Control.Path.reach h fr (path 0) g
  rw [Nat.zero_add] at eq
  exact ⟨g,t,u,by omega,last,fr,eq⟩

end GWBasic.Proofs.Text.Scalar
