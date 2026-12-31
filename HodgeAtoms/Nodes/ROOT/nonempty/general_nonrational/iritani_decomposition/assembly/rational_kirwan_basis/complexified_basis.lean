module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti

public import Other.AlgebraicTopology.Singular.CohomologyZero
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.euler_betti_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_block_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.unit_comparison
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

local notation "HCat" => fun (U : TopCat) n =>
  U.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n

/-- Bases of the rational cohomology in each degree complexify to bases of the complex
cohomology in each degree, and the unit complexifies to the unit. -/
theorem exists_complexified_degreewise_basis (Y : SmoothProjectiveComplexVariety) {ι : ℕ → Type}
    (β : ∀ q, Module.Basis (ι q) ℚ (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) q))
    (i₀ : ι 0) (hβ : β 0 i₀ = Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))) :
    ∃ b : ∀ q, Module.Basis (ι q) ℂ (HCat (TopCat.of (ComplexPoint Y.over)) q),
      b 0 i₀ = TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Y.over)) ∧
      ∀ q i, (eulerBettiComparison Y).symm
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm
          (DirectSum.of (fun n => HCat (TopCat.of (ComplexPoint Y.over)) n) q (b q i))) = 1 ⊗ₜ[ℚ] DirectSum.of _ q (β q i) := by
  classical
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  let V : ℕ → Type := fun q => Singular.Cohomology ℚ T q
  let W : ℕ → Type := fun q => HCat T q
  let φ : ∀ q, V q → W q := fun q a =>
    rationalToComplexCohomology T q ((cochainModelComparison ℚ T q).hom a)
  let F : (ℂ ⊗[ℚ] (⨁ q, V q)) ≃ₗ[ℂ] (⨁ q, W q) :=
    (eulerBettiComparison Y).trans (complexBettiToTauCeti T)
  let G : (ℂ ⊗[ℚ] (⨁ q, V q)) ≃ₗ[ℂ] (⨁ q, ℂ ⊗[ℚ] V q) :=
    TensorProduct.directSumRight (R := ℚ) (S := ℂ) (M₁' := ℂ) (M₂ := V)
  let H : (⨁ q, ℂ ⊗[ℚ] V q) ≃ₗ[ℂ] (⨁ q, W q) := G.symm.trans F
  have hPhi (q : ℕ) (a : V q) :
      eulerBettiRationalPhi Y (DirectSum.of V q a) = DirectSum.of W q (φ q a) := by
    refine DirectSum.ext fun r => ?_
    rw [eulerBettiRationalPhi_apply, DirectSum.of_apply, DirectSum.of_apply]
    by_cases h : q = r
    · subst h
      simp [φ, T]
    · simp [h]
  have hF_tmul (q : ℕ) (c : ℂ) (a : V q) :
      F (c ⊗ₜ[ℚ] DirectSum.of V q a) = DirectSum.of W q (c • φ q a) := by
    change complexBettiToTauCeti T (eulerBettiComparison Y (c ⊗ₜ[ℚ] DirectSum.of V q a)) = _
    rw [complexBettiToTauCeti_eulerBettiComparison_tmul, hPhi]
    exact (DirectSum.of_smul ℂ q c (φ q a)).symm
  have hG_symm (q : ℕ) (c : ℂ) (a : V q) :
      G.symm (DirectSum.of (fun i => ℂ ⊗[ℚ] V i) q (c ⊗ₜ[ℚ] a)) =
        c ⊗ₜ[ℚ] DirectSum.of V q a := by
    have h := TensorProduct.directSumRight_symm_lof_tmul (R := ℚ) (S := ℂ)
      (M₁' := ℂ) (M₂ := V) c q a
    simpa [G, DirectSum.lof_eq_of] using h
  have hH_tmul (q : ℕ) (c : ℂ) (a : V q) :
      H (DirectSum.of (fun i => ℂ ⊗[ℚ] V i) q (c ⊗ₜ[ℚ] a)) =
        DirectSum.of W q (c • φ q a) := by
    change F (G.symm (DirectSum.of (fun i => ℂ ⊗[ℚ] V i) q (c ⊗ₜ[ℚ] a))) = _
    rw [hG_symm q c a, hF_tmul q c a]
  let L : ∀ q, (ℂ ⊗[ℚ] V q) →ₗ[ℂ] W q := fun q =>
    (DirectSum.component ℂ ℕ W q).comp
      (H.toLinearMap.comp (DirectSum.lof ℂ ℕ (fun i => ℂ ⊗[ℚ] V i) q))
  have hL_tmul (q : ℕ) (c : ℂ) (a : V q) :
      L q (c ⊗ₜ[ℚ] a) = c • φ q a := by
    have h1 : (DirectSum.lof ℂ ℕ (fun i => ℂ ⊗[ℚ] V i) q (c ⊗ₜ[ℚ] a)) =
        DirectSum.of (fun i => ℂ ⊗[ℚ] V i) q (c ⊗ₜ[ℚ] a) :=
      DirectSum.lof_eq_of ℂ ℕ (fun i => ℂ ⊗[ℚ] V i) q (c ⊗ₜ[ℚ] a)
    simp only [L, LinearMap.comp_apply, h1]
    change (DirectSum.component ℂ ℕ W q)
      (H (DirectSum.of (fun i => ℂ ⊗[ℚ] V i) q (c ⊗ₜ[ℚ] a))) = c • φ q a
    rw [hH_tmul q c a]
    rw [← DirectSum.lof_eq_of ℂ ℕ W q (c • φ q a)]
    exact DirectSum.component.lof_self ℂ q (c • φ q a)
  have hHL : H.toLinearMap = DirectSum.lmap L := by
    refine DirectSum.linearMap_ext ℂ fun q => ?_
    refine LinearMap.ext fun z => ?_
    change H.toLinearMap (DirectSum.lof ℂ ℕ (fun i => ℂ ⊗[ℚ] V i) q z) =
      DirectSum.lmap L (DirectSum.lof ℂ ℕ (fun i => ℂ ⊗[ℚ] V i) q z)
    induction z using TensorProduct.inductionOn with
    | tmul c a =>
        change H (DirectSum.lof ℂ ℕ (fun i => ℂ ⊗[ℚ] V i) q (c ⊗ₜ[ℚ] a)) =
          DirectSum.lmap L (DirectSum.lof ℂ ℕ (fun i => ℂ ⊗[ℚ] V i) q (c ⊗ₜ[ℚ] a))
        have hLHS : H (DirectSum.lof ℂ ℕ (fun i => ℂ ⊗[ℚ] V i) q (c ⊗ₜ[ℚ] a)) =
            DirectSum.of W q (c • φ q a) := by
          rw [DirectSum.lof_eq_of]
          exact hH_tmul q c a
        rw [hLHS, DirectSum.lmap_lof, hL_tmul]
        exact (DirectSum.lof_eq_of ℂ ℕ W q (c • φ q a)).symm
    | add x y hx hy =>
        simp [map_add, hx, hy]
  have hH_lof (q : ℕ) (x : ℂ ⊗[ℚ] V q) :
      H (DirectSum.lof ℂ ℕ (fun i => ℂ ⊗[ℚ] V i) q x) =
        DirectSum.lof ℂ ℕ W q (L q x) := by
    have h := congrArg (fun f : (⨁ i, ℂ ⊗[ℚ] V i) →ₗ[ℂ] (⨁ i, W i) =>
      f (DirectSum.lof ℂ ℕ (fun i => ℂ ⊗[ℚ] V i) q x)) hHL
    change H.toLinearMap (DirectSum.lof ℂ ℕ (fun i => ℂ ⊗[ℚ] V i) q x) = _
    rw [DirectSum.lmap_lof] at h
    exact h
  have hL_inj : ∀ q, Function.Injective (L q) := by
    intro q x y hxy
    have hHxy : H (DirectSum.lof ℂ ℕ (fun i => ℂ ⊗[ℚ] V i) q x) =
        H (DirectSum.lof ℂ ℕ (fun i => ℂ ⊗[ℚ] V i) q y) := by
      rw [hH_lof, hH_lof, hxy]
    have h1 := H.injective hHxy
    have h2 := congrArg (DirectSum.component ℂ ℕ (fun i => ℂ ⊗[ℚ] V i) q) h1
    simpa [DirectSum.component.lof_self] using h2
  have hL_surj : ∀ q, Function.Surjective (L q) := by
    intro q w
    let y : ⨁ i, ℂ ⊗[ℚ] V i := H.symm (DirectSum.lof ℂ ℕ W q w)
    have hHy : H y = DirectSum.lof ℂ ℕ W q w := H.apply_symm_apply _
    have hcomp (j : ℕ) : (H y) j = L j (y j) := by
      have h := congrArg (fun f : (⨁ i, ℂ ⊗[ℚ] V i) →ₗ[ℂ] (⨁ i, W i) => f y) hHL
      change (H.toLinearMap y) j = L j (y j)
      rw [h]
      exact DirectSum.lmap_apply L y j
    have hsupp (j : ℕ) (hj : j ≠ q) : y j = 0 := by
      have hzero : (H y) j = 0 := by
        rw [hHy, DirectSum.lof_eq_of, DirectSum.of_apply]
        have hne : q ≠ j := fun hqj => hj hqj.symm
        simp [hne]
      have hLj : L j (y j) = 0 := by
        rw [← hcomp j]
        exact hzero
      exact hL_inj j (by simpa using hLj)
    have hy_support : y = DirectSum.lof ℂ ℕ (fun i => ℂ ⊗[ℚ] V i) q (y q) := by
      refine DirectSum.ext fun j => ?_
      by_cases hj : j = q
      · subst hj
        rw [DirectSum.lof_eq_of, DirectSum.of_apply]
        simp
      · rw [hsupp j hj, DirectSum.lof_eq_of, DirectSum.of_apply]
        have hne : q ≠ j := fun hqj => hj hqj.symm
        simp [hne]
    have hHlof : H (DirectSum.lof ℂ ℕ (fun i => ℂ ⊗[ℚ] V i) q (y q)) =
        DirectSum.lof ℂ ℕ W q w := by
      rw [← hy_support]
      exact hHy
    rw [hH_lof] at hHlof
    have h2 := congrArg (DirectSum.component ℂ ℕ W q) hHlof
    have hLq : L q (y q) = w := by
      simpa [DirectSum.component.lof_self] using h2
    exact ⟨y q, hLq⟩
  let eqL : ∀ q, (ℂ ⊗[ℚ] V q) ≃ₗ[ℂ] W q := fun q =>
    LinearEquiv.ofBijective (L q) ⟨hL_inj q, hL_surj q⟩
  let b : ∀ q, Module.Basis (ι q) ℂ (W q) := fun q =>
    ((β q).baseChange ℂ).map (eqL q)
  have hb_apply (q : ℕ) (i : ι q) : b q i = φ q (β q i) := by
    dsimp only [b]
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
    change L q (1 ⊗ₜ[ℚ] β q i) = φ q (β q i)
    rw [hL_tmul]
    simp
  refine ⟨b, ?_, ?_⟩
  · change b 0 i₀ = TopCat.singularCohomologyZeroOne (k := ℂ) T
    rw [hb_apply, hβ]
    let u0 : V 0 :=
      (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 0).mapIso
        (bettiHcCochainIso ℚ T).symm).toLinearEquiv.symm
        (TopCat.singularCohomologyZeroOne (k := ℚ) T))
    have hu0 : u0 = Singular.cohomologyUnitZero ℚ T := by
      rw [← cochainModelComparison_symm_singularCohomologyZeroOne (K := ℚ) T]
      change u0 = (cochainModelComparison ℚ T 0).symm.toLinearEquiv
        (TopCat.singularCohomologyZeroOne (k := ℚ) T)
      rw [cochainModelComparison_eq_homologyMapIso]
      rw [← CategoryTheory.Iso.toLinearEquiv_symm]
      have hiso :
          (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 0).mapIso
            (bettiHcCochainIso ℚ T).symm =
          HomologicalComplex.homologyMapIso (bettiHcCochainIso ℚ T).symm 0 := rfl
      dsimp only [u0]
      rw [hiso]
    have hU := complexBettiToTauCeti_eulerBettiComparison_unit Y
    dsimp only at hU
    rw [DirectSum.lof_eq_of] at hU
    have hF0 : complexBettiToTauCeti T (eulerBettiComparison Y
        (1 ⊗ₜ[ℚ] DirectSum.of V 0 u0)) = DirectSum.of W 0 (φ 0 u0) := by
      have h := hF_tmul 0 1 u0
      simpa [F, LinearEquiv.trans_apply] using h
    have hU' : DirectSum.of W 0 (φ 0 u0) =
        DirectSum.of W 0 (TopCat.singularCohomologyZeroOne (k := ℂ) T) := by
      rw [← hF0]
      exact hU
    have hphi0 : φ 0 u0 = TopCat.singularCohomologyZeroOne (k := ℂ) T :=
      DirectSum.of_injective 0 hU'
    rw [← hu0]
    exact hphi0
  · intro q i
    change (eulerBettiComparison Y).symm
      ((complexBettiToTauCeti T).symm (DirectSum.of W q (b q i))) =
        1 ⊗ₜ[ℚ] DirectSum.of V q (β q i)
    have hF_basis : F (1 ⊗ₜ[ℚ] DirectSum.of V q (β q i)) =
        DirectSum.of W q (b q i) := by
      rw [hF_tmul, hb_apply]
      simp
    have hC : complexBettiToTauCeti T
        (eulerBettiComparison Y (1 ⊗ₜ[ℚ] DirectSum.of V q (β q i))) =
        DirectSum.of W q (b q i) := by
      simpa [F, LinearEquiv.trans_apply] using hF_basis
    rw [← hC]
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

end HodgeAtoms
