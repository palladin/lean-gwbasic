import GWBasic.Core.Batch
import GWBasic.Spec.Execute

namespace GWBasic.Spec

def batch : Core.Batch.Driver State where
  initial := {}
  submit := submit
  step := step .file

end GWBasic.Spec
