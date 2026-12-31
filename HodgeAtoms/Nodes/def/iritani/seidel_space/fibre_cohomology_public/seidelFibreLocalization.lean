module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.localization
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreGrading

@[expose] public noncomputable section

namespace HodgeAtoms



section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]









end

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ) (d : {a : ℕ // 0 < a} → ℕ)


/-- The Novikov localization of the completed equivariant cohomology of a fibre. -/
@[blueprint "seidel_fibre_localization"]
def seidelFibreLocalization [IsCancelAdd M] (hwt : ∀ m, 0 ≤ wt m) : Type :=
  gradedNovikovBulkLocalization ℂ (SeidelFibreCohomology k Y) (seidelFibreGrading k Y) M degM wt d hwt


end

end HodgeAtoms
