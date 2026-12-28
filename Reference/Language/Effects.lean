namespace GWBasic.Reference

/-- One `step` per executed statement. A `PRINT` also requests integer output. -/
inductive BasicEffect : Type → Type where
  | step : BasicEffect Unit
  | printInt (value : Int) : BasicEffect Unit

end GWBasic.Reference
