module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.localization_map_public.gradedNovikovBulkLocalizationModule

public noncomputable section

namespace HodgeAtoms

variable (R : Type) [CommRing R] (H : Type) [AddCommGroup H] [Module R H]
  (GH : TauCeti.InternalGrading R H ℤ) (M : Type) [AddCommMonoid M] [IsCancelAdd M]
  (degM : M →+ ℤ) (wt : M →+ ℝ) (hwt : ∀ m, 0 ≤ wt m) (d : {a : ℕ // 0 < a} → ℕ)



/-- The canonical map from a graded Novikov and bulk completion to its Novikov localization. -/
@[blueprint "graded_novikov_bulk_to_localization"]
def gradedNovikovBulkToLocalization :
    letI := gradedNovikovBulkModule R H GH M degM wt d hwt
    gradedNovikovBulkCompletion R H GH M degM wt d →ₗ[AddMonoidAlgebra R M]
      gradedNovikovBulkLocalization R H GH M degM wt d hwt :=
  letI := gradedNovikovBulkModule R H GH M degM wt d hwt
  LocalizedModule.mkLinearMap (novikovMonomials R M)
    (gradedNovikovBulkCompletion R H GH M degM wt d)




end HodgeAtoms
