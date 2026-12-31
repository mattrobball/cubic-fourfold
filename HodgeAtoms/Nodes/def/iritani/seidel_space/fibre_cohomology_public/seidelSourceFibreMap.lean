module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.map
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreCompletion
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreFromLoop_degree

public noncomputable section

namespace HodgeAtoms



section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]









end

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ) (d : {a : ℕ // 0 < a} → ℕ)



/-- The source-fibre map from the completion of `H_T^*(Y)[z]` to the completion of the equivariant
cohomology of the fibre over `[1,0]`. -/
@[blueprint "seidel_source_fibre_map"]
def seidelSourceFibreMap :
    gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing Y ℂ) (borelLoopIntegerGrading Y)
      M degM wt d →ₗ[ℂ] seidelFibreCompletion 0 Y M degM wt d :=
  gradedNovikovBulkMap (borelLoopIntegerGrading Y) (seidelFibreGrading 0 Y) M degM wt d
    (seidelFibreFromLoop 0 Y).toLinearMap (seidelFibreFromLoop_degree 0 Y)

end

end HodgeAtoms
