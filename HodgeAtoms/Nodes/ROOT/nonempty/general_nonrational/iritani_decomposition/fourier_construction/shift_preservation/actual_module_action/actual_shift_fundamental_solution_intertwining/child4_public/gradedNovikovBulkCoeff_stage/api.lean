module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj

public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeAtoms

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))

/-- The coefficient of a homogeneous element at `(q, mb)` is the raw tensor coefficient of
any representative of its truncation at a filtration stage at least the stage used in the
definition of `gradedNovikovBulkCoeff` at `(q, mb)`. -/
theorem gradedNovikovBulkCoeff_of_stage_le (R : Type) [CommRing R]
    (H : Type) [AddCommGroup H] [Module R H] (GH : TauCeti.InternalGrading R H ℤ)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ) :
    let eP : ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) ≃ₗ[R]
        ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R]
          BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) :=
      TensorProduct.congr (LinearEquiv.refl R _)
        (BlowupCoefficientRings.bulkSuperParityAlgEquiv R d).toLinearEquiv
    ∀ (q : M) (mb : BulkIndex[d]) (w : ℤ)
      (y : gradedNovikovBulkCompletion R H GH M degM wt d)
      (_hy : y ∈ NativeFilteredGradedModuleCompletion.piece
        (gradedNovikovBulkGrading R H GH M degM d).piece
        (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
        (fun _ _ hmn => Submodule.map_mono
          (gradedNovikovBulkFiltration_antitone R H M wt d hmn)) w)
      (N : ℕ)
      (_hN : max (Nat.floor (max 0 (wt q)))
        (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1) ≤ N)
      (u : (gradedNovikovBulkGrading R H GH M degM d).piece w)
      (_hu : Submodule.Quotient.mk u = NativeFilteredGradedModuleCompletion.proj
        (gradedNovikovBulkGrading R H GH M degM d).piece
        (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
        (fun _ _ hmn => Submodule.map_mono
          (gradedNovikovBulkFiltration_antitone R H M wt d hmn)) w N y),
      gradedNovikovBulkCoeff R H GH M degM wt d q mb y =
        BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb
          (eP.symm u.1) := by
  intro eP q mb w y hy N hN u hu
  let GS := (gradedNovikovBulkGrading R H GH M degM d).piece
  let FS : ℕ → Submodule R _ :=
    fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap
  let hFS : Antitone FS :=
    fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H M wt d hmn)
  let stage : ℕ := max (Nat.floor (max 0 (wt q)))
    (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1)
  have hhom : ∀ {K₀ : Type} [AddCommGroup K₀] [Module R K₀] (G₀ : ℤ → Submodule R K₀)
      (F₀ : ℕ → Submodule R K₀) (hF₀ : Antitone F₀) (w0 : ℤ)
      (y0 : NativeFilteredGradedModuleCompletion.completion G₀ F₀ hF₀),
      y0 ∈ NativeFilteredGradedModuleCompletion.piece G₀ F₀ hF₀ w0 →
      NativeFilteredGradedModuleCompletion.equiv G₀ F₀ hF₀ y0 =
        DirectSum.lof R ℤ _ w0 (NativeFilteredGradedModuleCompletion.equiv G₀ F₀ hF₀ y0 w0) := by
    intro K₀ _ _ G₀ F₀ hF₀ w0 y0 hy0
    apply DFinsupp.ext
    intro v
    by_cases hv : v = w0
    · subst hv
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne w0 v _ hv]
      apply Limits.Concrete.limit_ext
      intro n
      have h0 := (NativeFilteredGradedModuleCompletion.mem_piece_iff G₀ F₀ hF₀ w0 y0).1 hy0 v
        n.unop hv
      rw [NativeFilteredGradedModuleCompletion.proj_eq_limit_π] at h0
      rw [map_zero]
      exact h0
  have hy_eq := hhom GS FS hFS w y hy
  unfold gradedNovikovBulkCoeff
  erw [← NativeFilteredGradedModuleCompletion.toModule_equiv GS FS hFS _ y]
  erw [hy_eq]
  erw [DirectSum.toModule_lof]
  extract_lets
  erw [LinearMap.comp_apply]
  erw [← NativeFilteredGradedModuleCompletion.proj_eq_limit_π GS FS hFS w stage y]
  have hfac : NativeFilteredGradedModuleCompletion.proj GS FS hFS w stage y =
      Submodule.Quotient.mk u := by
    have h1 : NativeFilteredGradedModuleCompletion.proj GS FS hFS w stage y =
        (Submodule.factor (Submodule.comap_mono (f := (GS w).subtype) (hFS hN)))
          (NativeFilteredGradedModuleCompletion.proj GS FS hFS w N y) := by
      rw [NativeFilteredGradedModuleCompletion.proj_eq_limit_π GS FS hFS w stage y,
        NativeFilteredGradedModuleCompletion.proj_eq_limit_π GS FS hFS w N y]
      exact (NativeFilteredGradedModuleCompletion.limit_factor GS FS hFS w N stage hN
        ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS y) w)).symm
    rw [h1, ← hu]
    exact Submodule.factor_mk _ _
  rw [hfac]
  erw [Submodule.liftQ_apply]

end HodgeAtoms
