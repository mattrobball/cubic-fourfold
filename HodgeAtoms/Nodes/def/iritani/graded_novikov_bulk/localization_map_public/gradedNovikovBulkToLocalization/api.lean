module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.localization_map_public.gradedNovikovBulkToLocalization
import all HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.localization_map_public.gradedNovikovBulkToLocalization

public noncomputable section

namespace HodgeAtoms

variable (R : Type) [CommRing R] (H : Type) [AddCommGroup H] [Module R H]
  (GH : TauCeti.InternalGrading R H ℤ) (M : Type) [AddCommMonoid M] [IsCancelAdd M]
  (degM : M →+ ℤ) (wt : M →+ ℝ) (hwt : ∀ m, 0 ≤ wt m) (d : {a : ℕ // 0 < a} → ℕ)

/-- The canonical map from a graded Novikov and bulk completion to its Novikov localization
sends `x` to the fraction `x / 1`. -/
theorem gradedNovikovBulkToLocalization_apply
    (x : gradedNovikovBulkCompletion R H GH M degM wt d) :
    letI := gradedNovikovBulkModule R H GH M degM wt d hwt
    gradedNovikovBulkToLocalization R H GH M degM wt hwt d x =
      LocalizedModule.mk x 1 := by
  unfold gradedNovikovBulkToLocalization
  letI := gradedNovikovBulkModule R H GH M degM wt d hwt
  exact LocalizedModule.mkLinearMap_apply (novikovMonomials R M)
    (gradedNovikovBulkCompletion R H GH M degM wt d) x

end HodgeAtoms
