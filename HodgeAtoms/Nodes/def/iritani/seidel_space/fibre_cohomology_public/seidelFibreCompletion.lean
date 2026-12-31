module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreGrading

@[expose] public noncomputable section

namespace HodgeAtoms



section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]









end

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ) (d : {a : ℕ // 0 < a} → ℕ)

/-- The graded Novikov and bulk completion of the equivariant cohomology of a fibre of a Seidel
fibration. -/
@[blueprint "seidel_fibre_completion"]
def seidelFibreCompletion : ModuleCat ℂ :=
  gradedNovikovBulkCompletion ℂ (SeidelFibreCohomology k Y) (seidelFibreGrading k Y) M degM wt d



end

end HodgeAtoms
