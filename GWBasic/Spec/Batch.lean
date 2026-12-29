import GWBasic.Core.Batch
import GWBasic.Spec.Session

namespace GWBasic.Spec

def batch : Core.Batch.Driver Session.State where
  initial := Session.boot
  submit := fun state line =>
    match state with
    | .input _ work => .running (submit { work } line)
    | .running s => .running (submit s line)
    | .answer _ s req => .answer ⟨.ready, line⟩ s req
  step := Session.cycleWith .file

end GWBasic.Spec
