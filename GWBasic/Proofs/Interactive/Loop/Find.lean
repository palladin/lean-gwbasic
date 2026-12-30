import GWBasic.Proofs.Interactive.Loop.Leave
import GWBasic.Proofs.Interactive.Loop.Position
import GWBasic.Proofs.Interactive.Loop.Fetch

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open AArch64

verify_pc L.seekLoop .. L.seekLoop_8

def lookup : Stack.Lookup pc%L.seekLoop pc%L.noFor pc%L.seekLoop_12 :=
  ⟨pc%L.seekLoop_4,fun _ _ => more (step%L.seekLoop _),
    fun _ _ => (more (step%L.seekLoop_4 _)).trans (more (step%L.seekLoop_8 _))⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
