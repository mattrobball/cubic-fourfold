module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.localization_map_public.gradedNovikovBulkLocalizationModule
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLocalization

@[expose] public noncomputable section

namespace HodgeAtoms

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
  (M : Type) [AddCommMonoid M] [IsCancelAdd M] (degM : M →+ ℤ) (wt : M →+ ℝ)
  (hwt : ∀ m, 0 ≤ wt m) (d : {a : ℕ // 0 < a} → ℕ)

/-- The additive group structure of the localized completed fibre module. -/
instance seidelFibreLocalizationAddCommGroup :
    AddCommGroup (seidelFibreLocalization k Y M degM wt d hwt) :=
  gradedNovikovBulkLocalizationAddCommGroup ℂ (SeidelFibreCohomology k Y) (seidelFibreGrading k Y)
    M degM wt hwt d



end HodgeAtoms
