import GWBasic.Proofs.Interactive.Store.Code

/-! A numbered edit either reaches an error before writing the program
or reaches edited with the updated listing ready to clear variables. -/

namespace GWBasic.Proofs.Interactive.Entry.Store

open AArch64

namespace Extended

def region : GWBasic.Proofs.Text.Block.Region where
  cut pc := pc == textpc%L.edited || pc == textpc%L.edited_4 ||
    pc == textpc%L.memoryError || pc == textpc%L.undefinedLine ||
    pc == textpc%L.eraseProgram_12 || pc == textpc%L.runFrom_8 || pc == textpc%L.runAll_4 ||
    pc == textpc%L.seekTarget_8 || pc == textpc%L.editLine_12 || pc == textpc%L.listNext ||
    pc == textpc%L.beginLine

noncomputable def exec := GWBasic.Proofs.Text.Block.exec region

theorem more {gas pc dst s t}
    (h : GWBasic.Proofs.Text.Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == GWBasic.Proofs.Text.ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  GWBasic.Proofs.Text.Block.more h inside (fun _ impossible => False.elim impossible)

/-- The extra word markers are above ASCII. A record walker only needs
to distinguish a literal byte from the NUL and numeric payload tags. -/
def Printable (c : Char) := 32 ≤ c.toNat ∧ c.toNat ≤ 255
def CodeOK (ts : Spec.Code) := ∀ c, Spec.Token.char c ∈ ts → Printable c
abbrev Source := CodeOK

theorem source_ok {body} (src : Source body) : CodeOK body := src

theorem CodeOK.sub {ts us} (h : CodeOK ts) (sub : us ⊆ ts) : CodeOK us :=
  fun c m => h c (sub m)

theorem CodeOK.append {ts us} (h : CodeOK ts) (g : CodeOK us) : CodeOK (ts ++ us) :=
  fun c m => (List.mem_append.mp m).elim (h c) (g c)

end Extended

open Lean Elab Tactic Parser.Tactic in
elab "store_pc " lo:ident " .. " hi:ident : tactic => do
  unless (`GWBasic.Proofs.Interactive.Entry.Store.Extended).isPrefixOf (← getCurrNamespace) do
    evalTactic (← `(tactic| execute_pc $lo:ident .. $hi:ident))
    return
  let start ← ofExcept (GWBasic.Proofs.Text.Block.address lo)
  let stop ← ofExcept (GWBasic.Proofs.Text.Block.address hi)
  unless start ≤ stop do throwError "expected ordered instruction addresses"
  let mut rules := #[]
  for addr in [start : stop+1 : 4] do
    let lemma := mkIdent s!"textAt{addr}".toName
    rules := rules.push (← `(rwRule| Extended.more ($lemma _)))
  evalTactic (← `(tactic| rw [$rules,*]))

end GWBasic.Proofs.Interactive.Entry.Store
