import GWBasic.Proofs.Text.Expression.KeySpec
import GWBasic.Proofs.Text.Expression.Call
import GWBasic.Proofs.Text.Expression.Word
import GWBasic.Proofs.Text.Listing.Read
import GWBasic.Proofs.Text.Statement.Invalid

/-! If the dispatch table selects a bare letter, the source statement
also starts with an ordinary identifier. Reserved names have their own tokens. -/

namespace GWBasic.Proofs.Text.Assignment

open Core AArch64 Interactive Expression
open Interactive.Entry.Flow (head packed splitArgs split_cons)
open Statement (Command handler body normalized route)
open Spec (Code Token)
open Control (Tail)
open Record (unpack)

variable {w : Spec.Workspace} {env : Runtime} {c : Char} {xs : Code}

theorem implicitInput (cmd : Command w env) (start : handler (body cmd.row) = .assignment) :
    Input cmd.row (normalized cmd.row) ∧
    ∃ c xs, args (normalized cmd.row) = .char c :: xs ∧
      (Spec.identifier (.char c :: xs)).1 ∉ Statement.commandNames ∧
      Spec.Parser.splitStatement (unpack (normalized cmd.row)) =
        (.char c :: xs,rest (normalized cmd.row)) := by
  have alpha : ∀ b : UInt8, (if b = 0 ∨ b = 39 then Statement.Handler.endLine else route b) =
      .assignment → 65 ≤ b.toNat ∧ b.toNat ≤ 90 := by decide +kernel
  rw [Statement.physical cmd.ok] at start
  have range := alpha (head (normalized cmd.row)) start
  have full := Tail.start cmd.ok
  obtain ⟨ts,eq⟩ := Control.Path.symbol full.toTokens (b:=head (normalized cmd.row)) rfl (by omega) (by omega)
  generalize normal : normalized cmd.row = zs at full eq range ⊢
  generalize head zs = b at range eq
  have begins : Screen.Begins zs := normal ▸ cmd.row.begins.skip
  rw [eq] at full begins ⊢
  let c := Char.ofNat b.toNat
  have code : c.toNat = b.toNat := Interactive.Entry.Reader.char_code b
  have small : c.toNat ≤ 126 := by omega
  have space : c ≠ ' ' := by intro h;rw [h] at code;change 32 = _ at code;omega
  have colon : c ≠ ':' := by intro h;rw [h] at code;change 58 = _ at code;omega
  have com : c ≠ '\'' := by intro h;rw [h] at code;change 39 = _ at code;omega
  have qt : c ≠ '"' := by intro h;rw [h] at code;change 34 = _ at code;omega
  have align : Screen.Aligned (.char c :: ts) := begins.character
  have free := Expression.ordinary align small
  have parse : unpack (.char c :: ts) = .char c :: unpack ts := by
    simp [unpack,Record.unpackToken,Record.expandByte,small]
  have split := split_cons (x:=.char c) (unpack ts) (by simpa) (by simpa) (by simpa)
  have first : args (.char c :: ts) = .char c :: args ts := by rw [args,parse,split]
  change ¬Spec.textKeywords.contains (Spec.identifier (args (.char c :: ts))).1 = true at free
  rw [first] at free
  refine ⟨⟨full,align,fun ys e => space (Token.char.inj (List.cons.inj e).1)⟩,c,args ts,first,?_,?_⟩
  · have all : ∀ name ∈ Statement.commandNames, Spec.textKeywords.contains name := by decide +kernel
    exact fun mem => free (all _ mem)
  · change Spec.Parser.splitStatement (unpack (.char c :: ts)) = (.char c :: args ts,rest (.char c :: ts))
    rw [rest,parse]
    have same : Spec.Parser.splitStatement (.char c :: unpack ts) = splitArgs (.char c :: unpack ts) := by
      simp [Spec.Parser.splitStatement,com,splitArgs]
      rfl
    rw [same,split]
end GWBasic.Proofs.Text.Assignment
