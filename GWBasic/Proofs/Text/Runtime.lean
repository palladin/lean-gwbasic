import GWBasic.Spec.Commands

/-! The variables, screen column and BASIC stack travel together from one
statement boundary to the next. The specification keeps its pending
command separately from the mutable environment. -/

namespace GWBasic.Proofs.Text

structure Runtime extends Spec.Environment where
  column : Nat
  bound : column ≤ 80
  stack : List Spec.Frame

namespace Runtime

instance : Coe Runtime Spec.Environment := ⟨toEnvironment⟩

def initial (env : Spec.Environment) : Runtime := ⟨env,0,Nat.zero_le _,[]⟩

abbrev state (env : Runtime) (w : Spec.Workspace) (pending : Spec.Pending) : Spec.State :=
  {work := w,column := env.column,stack := env.stack,pending}

def move (env : Runtime) (column : Nat) (bound : column ≤ 80) : Runtime :=
  {env with column,bound}

abbrev reset (env : Runtime) := env.move 0 (Nat.zero_le _)

def clear (env : Runtime) : Runtime :=
  {env with toEnvironment := env.toEnvironment.clear,stack := []}

end Runtime

end GWBasic.Proofs.Text
