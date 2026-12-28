import GWBasic.Proofs.AArch64.Batch

namespace GWBasic.Tests

open GWBasic.Core
open GWBasic.AArch64 (initial runKraken)

example (rows : Batch.Rows) :
    Agree (Batch.run AArch64.Model.batch rows).run (Batch.run AArch64.batch rows).run :=
  AArch64.File.model_file_correct rows

example : Agree (AArch64.Model.session AArch64.Model.boot).run (runKraken initial).run :=
  AArch64.model_boot_correct

end GWBasic.Tests
