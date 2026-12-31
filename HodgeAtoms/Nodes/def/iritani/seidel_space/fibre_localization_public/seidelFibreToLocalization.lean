module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.localization_map_public.gradedNovikovBulkToLocalization
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreCompletion
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_localization

public noncomputable section

namespace HodgeAtoms

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
  (M : Type) [AddCommMonoid M] [IsCancelAdd M] (degM : M →+ ℤ) (wt : M →+ ℝ)
  (hwt : ∀ m, 0 ≤ wt m) (d : {a : ℕ // 0 < a} → ℕ)



/-- The canonical map from the completed fibre module to its Novikov localization. -/
@[blueprint "seidel_fibre_to_localization"]
def seidelFibreToLocalization :
    seidelFibreCompletion k Y M degM wt d →+ seidelFibreLocalization k Y M degM wt d hwt :=
  letI := gradedNovikovBulkModule ℂ (SeidelFibreCohomology k Y) (seidelFibreGrading k Y)
    M degM wt d hwt
  (gradedNovikovBulkToLocalization ℂ (SeidelFibreCohomology k Y) (seidelFibreGrading k Y)
    M degM wt hwt d).toAddMonoidHom

end HodgeAtoms
