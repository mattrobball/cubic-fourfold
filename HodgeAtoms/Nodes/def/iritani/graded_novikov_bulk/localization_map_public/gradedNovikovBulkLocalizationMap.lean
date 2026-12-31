module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.localization_map_public.gradedNovikovBulkLocalizationModule
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.localization_map_public.gradedNovikovBulkMap_smul

public noncomputable section

namespace HodgeAtoms

variable (R : Type) [CommRing R] (H : Type) [AddCommGroup H] [Module R H]
  (GH : TauCeti.InternalGrading R H ℤ) (M : Type) [AddCommMonoid M] [IsCancelAdd M]
  (degM : M →+ ℤ) (wt : M →+ ℝ) (hwt : ∀ m, 0 ≤ wt m) (d : {a : ℕ // 0 < a} → ℕ)




variable {H} {H' : Type} [AddCommGroup H'] [Module R H'] (GH' : TauCeti.InternalGrading R H' ℤ)


/-- The map of Novikov localizations induced by a degree-preserving linear map. -/
@[blueprint "graded_novikov_bulk_localization_map"]
def gradedNovikovBulkLocalizationMap (f : H →ₗ[R] H')
    (hf : ∀ w, GH.piece w ≤ (GH'.piece w).comap f) :
    gradedNovikovBulkLocalization R H GH M degM wt d hwt →ₗ[AddMonoidAlgebra R M]
      gradedNovikovBulkLocalization R H' GH' M degM wt d hwt :=
  letI := gradedNovikovBulkModule R H GH M degM wt d hwt
  letI := gradedNovikovBulkModule R H' GH' M degM wt d hwt
  IsLocalizedModule.map (novikovMonomials R M)
    (LocalizedModule.mkLinearMap (novikovMonomials R M)
      (gradedNovikovBulkCompletion R H GH M degM wt d))
    (LocalizedModule.mkLinearMap (novikovMonomials R M)
      (gradedNovikovBulkCompletion R H' GH' M degM wt d))
    { toFun := gradedNovikovBulkMap GH GH' M degM wt d f hf
      map_add' := map_add _
      map_smul' := gradedNovikovBulkMap_smul R GH M degM wt hwt d GH' f hf }

end HodgeAtoms
