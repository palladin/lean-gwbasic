import GWBasic.Proofs.Text.Verify

/-! The two quotations share large blocks whose addresses differ. Check
the same proof scripts twice. The second pass resolves references to
labels and instruction lemmas against the text image. All other terms
are elaborated normally in the Extended namespace. -/

namespace GWBasic.Proofs.Text

open Lean Elab Command

private partial def relocate (s : Syntax) : MacroM Syntax := do
  match s with
  | `(verify_pc $lo:ident .. $hi:ident) => return ← `(verify_text $lo .. $hi)
  | `(verify_pc $pc:ident) => return ← `(verify_text $pc .. $pc)
  | `(pc%$id:ident) => return ← `(textpc%$id)
  | `(step%$id:ident) => return ← `(textstep%$id)
  | _ => return s.setArgs (← s.getArgs.mapM relocate)

/- The string-aware image shares the numerical part of readPacked.
Labels in a numeric body refer to this part, after the width test. -/
private partial def numericLabel (s : Syntax) : Syntax :=
  if s.isIdent then
    match s.getId with
    | .str `L label =>
      if label == "readPacked" || label.startsWith "readPacked_" then
        mkIdentFrom s (.str `L (label.replace "readPacked" "readNumeric"))
      else s
    | _ => s
  else s.setArgs (s.getArgs.map numericLabel)

private def elaborateText (ns : Ident) (cs : Array (TSyntax `command)) : CommandElabM Unit := do
  elabCommand (← `(namespace $ns))
  for c in cs do
    let extended ← liftMacroM (relocate c)
    elabCommand extended
  elabCommand (← `(end $ns))

private def elaborateBoth (ns : Ident) (cs : Array (TSyntax `command)) : CommandElabM Unit := do
  for c in cs do elabCommand c
  elaborateText ns cs

elab "numeric_images" cs:command* "end_images" : command => do
  for c in cs do elabCommand c
  elaborateText (mkIdent `Scan.Extended) (cs.map fun c => ⟨numericLabel c.raw⟩)

elab "open_packed" : command => do
  let ns := if (`GWBasic.Proofs.Interactive.Entry.Scan.Extended).isPrefixOf (← getCurrNamespace) then
    `GWBasic.Proofs.Interactive.Entry.Scan.Extended.Packed
  else `GWBasic.Proofs.Interactive.Entry.Packed
  elabCommand (← `(open $(mkIdent ns):ident))

/-- Unsigned decimal output also runs in a listing, where EDIT can
capture the bytes and the numeric formatter writes a scratch buffer. -/
elab "display_images" cs:command* "end_images" : command => do
  elaborateBoth (mkIdent `Extended) cs
  elaborateText (mkIdent `ForListing) cs

/-- Decimal input has three clients. VAL reuses the text image at the same
addresses with a separate buffer invariant and a register return convention. -/
elab "decimal_images" cs:command* "end_images" : command => do
  let ns := mkIdent `Decimal
  let decls := #[← `(namespace $ns)] ++ cs ++ #[← `(end $ns)]
  elaborateBoth (mkIdent `Extended) decls
  elaborateText (mkIdent `Extended.Decimal.Val) cs

elab "both_images" cs:command* "end_images" : command =>
  elaborateBoth (mkIdent `Extended) cs

elab "both_images_in " ns:ident cs:command* "end_images" : command =>
  elaborateBoth ns cs

namespace Block

open AArch64 Interactive.Entry ImageIndex

noncomputable def exec (region : Region) (gas : Nat) (pc : Int64) (s : CPU.State) : Trace :=
  run region gas (located pc s)

theorem more {region : Region} {gas pc dst s t}
    (h : atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == pollPC) = false) (low : Kept region s t) :
    exec region (gas+1) pc s = exec region gas dst t := by
  unfold exec
  rw [run]
  change (region.cut (located pc s).pc || (located pc s).pc == pollPC) = false at inside
  change Kept region (located pc s) (located dst t) at low
  unfold atInstruction at h
  unfold located at *
  rw [inside, ite_eq_right (by decide : ¬ false = true), h]
  exact ite_eq_left low

theorem exit {region : Region} {pc : Int64} (h : region.cut pc = true) (gas : Nat)
    (s : CPU.State) : exec region gas pc s = stop gas (located pc s) := by
  cases gas with
  | zero => rfl
  | succ g =>
    rw [exec, run]
    simp only [located, h, Bool.true_or, ↓reduceIte]

end Block

end GWBasic.Proofs.Text

namespace GWBasic.Proofs.Interactive.Entry.Extended

open AArch64 Text.Block Text.ImageIndex

/-- Exit points have distinct, visible states even if no BASIC I/O has
occurred. For the reader these are blank, malformed, and ready to scan. -/
def readerExit (pc : Int64) : Bool :=
  pc == textpc%L.accept || pc == textpc%L.syntax || pc == textpc%L.directInput

def reader : Region where
  cut := readerExit
  protect i := i < 65536 ∧ i ≠ 877

noncomputable def exec := Text.Block.exec reader

theorem more {gas pc dst s t}
    (h : Text.Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (readerExit pc || pc == pollPC) = false := by decide +kernel)
    (low : Kept reader s t := by intro i hi; rfl) :
    exec (gas+1) pc s = exec gas dst t := Text.Block.more h inside low

theorem exit {pc : Int64} (h : readerExit pc = true) (gas : Nat) (s : CPU.State) :
    exec gas pc s = stop gas (located pc s) := Text.Block.exit (region := reader) h gas s

verify_text L.submitLine_40 .. L.firstChar_4

end GWBasic.Proofs.Interactive.Entry.Extended
