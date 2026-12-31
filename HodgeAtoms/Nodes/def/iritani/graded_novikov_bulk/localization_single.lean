module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api

public noncomputable section

namespace HodgeAtoms

section

variable (R : Type) [CommRing R] (H : Type) [AddCommGroup H] [Module R H]
  (GH : TauCeti.InternalGrading R H ℤ) (M : Type) [AddCommMonoid M]
  (degM : M →+ ℤ) (wt : M →+ ℝ) (d : {a : ℕ // 0 < a} → ℕ)

/-- A single monoid-algebra term acts by scalar multiplication after Novikov coefficient translation. -/
@[blueprint "HodgeAtoms.gradedNovikovBulkModule_single"]
theorem gradedNovikovBulkModule_single [IsCancelAdd M] (hwt : ∀ m, 0 ≤ wt m) (δ : M) :
    letI := gradedNovikovBulkModule R H GH M degM wt d hwt
    ∃ φ : Module.End R (gradedNovikovBulkCompletion R H GH M degM wt d),
      (∀ (x : gradedNovikovBulkCompletion R H GH M degM wt d) (q : M)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
          Finset {a : {n : ℕ // 0 < n} // Odd (d a)}),
        gradedNovikovBulkCoeff R H GH M degM wt d q mb (φ x) =
          ∑ᶠ p : {p : M // p + δ = q}, gradedNovikovBulkCoeff R H GH M degM wt d p.val mb x) ∧
      ∀ (a : R) (x : gradedNovikovBulkCompletion R H GH M degM wt d),
        AddMonoidAlgebra.single δ a • x = a • φ x := by
  letI := gradedNovikovBulkModule R H GH M degM wt d hwt
  let Φ := (gradedNovikovBulkMonomialAction_existsUnique R H GH M degM wt d hwt).choose
  refine ⟨Φ (Multiplicative.ofAdd δ),
    (gradedNovikovBulkMonomialAction_existsUnique R H GH M degM wt d hwt).choose_spec.1 δ, ?_⟩
  intro a x
  change (AddMonoidAlgebra.lift R _ M Φ) (AddMonoidAlgebra.single δ a) x =
    a • Φ (Multiplicative.ofAdd δ) x
  rw [AddMonoidAlgebra.lift_single, LinearMap.smul_apply]

end

end HodgeAtoms
