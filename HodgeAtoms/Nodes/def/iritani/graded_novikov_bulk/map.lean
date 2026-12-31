module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api

public noncomputable section

namespace HodgeAtoms

variable {R : Type} [CommRing R] {H H' : Type} [AddCommGroup H] [Module R H] [AddCommGroup H']
  [Module R H'] (GH : TauCeti.InternalGrading R H ℤ) (GH' : TauCeti.InternalGrading R H' ℤ)
  (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ) (d : {a : ℕ // 0 < a} → ℕ)

/-- A linear map preserving degrees extends uniquely, coefficient by coefficient, to the graded
Novikov and bulk completions. -/
@[blueprint "graded_novikov_bulk_map_exists_unique"]
theorem gradedNovikovBulkMap_existsUnique (f : H →ₗ[R] H')
    (hf : ∀ w, GH.piece w ≤ (GH'.piece w).comap f) :
    ∃! F : gradedNovikovBulkCompletion R H GH M degM wt d →ₗ[R]
        gradedNovikovBulkCompletion R H' GH' M degM wt d,
      ∀ x q mb, gradedNovikovBulkCoeff R H' GH' M degM wt d q mb (F x) =
        f (gradedNovikovBulkCoeff R H GH M degM wt d q mb x) := by
  obtain ⟨F, hF⟩ := gradedNovikovBulkCoeff_map_exists R GH GH' M degM wt d f hf
  refine ⟨F, hF, fun G hG => LinearMap.ext fun x =>
    gradedNovikovBulkCoeff_ext R H' GH' M degM wt d fun q mb => ?_⟩
  rw [hG, hF]

/-- The coefficientwise extension of a degree-preserving linear map to the graded Novikov and bulk
completions. -/
@[blueprint "graded_novikov_bulk_map"]
def gradedNovikovBulkMap (f : H →ₗ[R] H') (hf : ∀ w, GH.piece w ≤ (GH'.piece w).comap f) :
    gradedNovikovBulkCompletion R H GH M degM wt d →ₗ[R]
      gradedNovikovBulkCompletion R H' GH' M degM wt d :=
  (gradedNovikovBulkMap_existsUnique GH GH' M degM wt d f hf).choose

/-- Each coefficient of the coefficientwise extension of `f` is `f` of the coefficient. -/
theorem gradedNovikovBulkMap_coeff (f : H →ₗ[R] H')
    (hf : ∀ w, GH.piece w ≤ (GH'.piece w).comap f)
    (x : gradedNovikovBulkCompletion R H GH M degM wt d) (q : M)
    (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) :
    gradedNovikovBulkCoeff R H' GH' M degM wt d q mb (gradedNovikovBulkMap GH GH' M degM wt d f hf x) =
      f (gradedNovikovBulkCoeff R H GH M degM wt d q mb x) :=
  (gradedNovikovBulkMap_existsUnique GH GH' M degM wt d f hf).choose_spec.1 x q mb

end HodgeAtoms
