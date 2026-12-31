module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.rational_complex_comparison.cup_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.rational_complex_comparison.integral_homology_cycle_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.rational_complex_comparison.betti_hc_ulift_evaluation_on_cycle
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.rational_complex_comparison.kronecker_evaluation_coefficient_compatibility
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring

/-!
# Rationality of the Poincaré pairing under coefficient extension

The rational cup pairing is evaluation of the rational Alexander–Whitney product
(Tau Ceti's `TopCat.singularCup`, the product of the graded cohomology ring
`singularCohomologyGSemiring` on `⨁ₖ Hᵏ(T; ℚ)`)
on the rational coefficient image of the integral fundamental class.  The maps in
this statement are the native Tau Ceti singular cohomology, the project coefficient
maps, and the integral fundamental class; no second cohomology or cycle model is
introduced.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The rational Poincaré pairing and its coefficient comparison with the native
complex Poincaré pairing.  The rational trace is evaluation on the rational image
of the integral fundamental class; multiplication is the Alexander–Whitney product
in the graded cohomology ring `singularCohomologyGSemiring` (`singularCohomologyCupAlgebra`). -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.rational_complex_comparison"]
theorem rational_complex_comparison (N : ℕ)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left]
    [AlgebraicGeometry.SmoothOfRelativeDimension N Y.hom]
    [AlgebraicGeometry.IsProjective Y.hom] [ConnectedSpace Y.left] :
    let X := AlgebraicGeometry.ComplexPoint Y
    let T : TopCat.{0} := TopCat.of X
    let HQmod : ℕ → ModuleCat.{0} ℚ := fun k => (TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k).obj (Opposite.op T)
    let HCmod : ℕ → ModuleCat.{0} ℂ := fun k => (TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k).obj (Opposite.op T)
    let HQ : ℕ → Type := fun k => T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
    let HC := fun k => ↑(HCmod k)
    let V_Q := DirectSum ℕ HQ
    let V_C := DirectSum ℕ (fun k => Cohomology ℂ T k)
    letI : AlgebraicGeometry.Smooth Y.hom :=
      AlgebraicGeometry.SmoothOfRelativeDimension.smooth (n := N) (f := Y.hom)
    let e_Q : ∀ j, HQ j ≃ₗ[ℚ] Cohomology ℚ T j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) T))).toLinearEquiv
    let e_C : ∀ j, HC j ≃ₗ[ℂ] Cohomology ℂ T j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv
    let fundamentalClass : Homology ℤ T (2 * N) :=
      Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class N Y))
    let fundamentalClass_Q : Homology ℚ T (2 * N) :=
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T (2 * N)
        fundamentalClass
    let rationalTrace : HQ (2 * N) →ₗ[ℚ] ℚ :=
      { toFun := fun γ =>
          (cohomologyEquivDualHomology ℚ T (2 * N)
            (e_Q (2 * N) γ)) fundamentalClass_Q
        map_add' := by intro a b; simp
        map_smul' := by intro c a; simp }
    let rationalIntegration : V_Q →ₗ[ℚ] ℚ :=
      rationalTrace.comp (DirectSum.component ℚ ℕ HQ (2 * N))
    let B_Q : V_Q → V_Q → ℚ := fun α β => rationalIntegration (α * β)
    let j_QC : V_Q →+ V_C :=
      DirectSum.map (fun k =>
        ((e_C k).toAddEquiv.toAddMonoidHom).comp
          (((actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv.toAddEquiv.toAddMonoidHom).comp
            (((rationalToComplexBettiCoefficients T).1.2.1 k).hom.toAddMonoidHom.comp
              ((actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv.symm.toAddEquiv.toAddMonoidHom))))
    let B_C := Classical.choose (poincare_pairing N Y)
    (∀ α₁ α₂ β : V_Q,
      B_Q (α₁ + α₂) β = B_Q α₁ β + B_Q α₂ β) ∧
    (∀ c : ℚ, ∀ α β : V_Q,
      B_Q (c • α) β = c * B_Q α β) ∧
    (∀ α β₁ β₂ : V_Q,
      B_Q α (β₁ + β₂) = B_Q α β₁ + B_Q α β₂) ∧
    (∀ c : ℚ, ∀ α β : V_Q,
      B_Q α (c • β) = c * B_Q α β) ∧
    (∀ α β : V_Q,
      B_C (j_QC α) (j_QC β) =
        (algebraMap ℚ ℂ) (B_Q α β)) := by
  intro X T HQmod HCmod HQ HC V_Q V_C e_Q e_C fundamentalClass fundamentalClass_Q
  intro rationalTrace rationalIntegration B_Q j_QC B_C
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α₁ α₂ β
    show rationalIntegration ((α₁ + α₂) * β) = _
    rw [add_mul, map_add]
  · intro c α β
    show rationalIntegration ((c • α) * β) = c * rationalIntegration (α * β)
    rw [smul_mul_assoc, map_smul, smul_eq_mul]
  · intro α β₁ β₂
    show rationalIntegration (α * (β₁ + β₂)) = _
    rw [mul_add, map_add]
  · intro c α β
    show rationalIntegration (α * (c • β)) = c * rationalIntegration (α * β)
    rw [mul_smul_comm, map_smul, smul_eq_mul]
  · intro α β
    have hJ : ∀ α₁ α₂ : V_Q, j_QC (α₁ + α₂) = j_QC α₁ + j_QC α₂ :=
      fun _ _ => map_add j_QC _ _
    have hBC1 : ∀ x₁ x₂ y : V_C, B_C (x₁ + x₂) y = B_C x₁ y + B_C x₂ y := by
      intro x₁ x₂ y
      rw [map_add, LinearMap.add_apply]
    have hBC2 : ∀ x y₁ y₂ : V_C, B_C x (y₁ + y₂) = B_C x y₁ + B_C x y₂ := by
      intro x y₁ y₂
      rw [map_add]
    have hBQ1 : ∀ α₁ α₂ β : V_Q, B_Q (α₁ + α₂) β = B_Q α₁ β + B_Q α₂ β := by
      intro α₁ α₂ β
      show rationalIntegration ((α₁ + α₂) * β) = _
      rw [add_mul, map_add]
    have hBQ2 : ∀ α β₁ β₂ : V_Q, B_Q α (β₁ + β₂) = B_Q α β₁ + B_Q α β₂ := by
      intro α β₁ β₂
      show rationalIntegration (α * (β₁ + β₂)) = _
      rw [mul_add, map_add]
    have hAlg : ∀ q₁ q₂ : ℚ, algebraMap ℚ ℂ (q₁ + q₂) = algebraMap ℚ ℂ q₁ + algebraMap ℚ ℂ q₂ :=
      fun _ _ => map_add _ _ _
    have hHom : ∀ (p q : ℕ) (a : HQ p) (b : HQ q),
        B_C (j_QC (DirectSum.of HQ p a)) (j_QC (DirectSum.of HQ q b))
        = algebraMap ℚ ℂ (B_Q (DirectSum.of HQ p a) (DirectSum.of HQ q b)) := by
      intro p q a b
      have hj_of : ∀ k (x : HQ k),
          j_QC (DirectSum.of HQ k x)
          = DirectSum.of (fun k => Cohomology ℂ T k) k ((j_QC (DirectSum.of HQ k x)) k) := by
        intro k x
        have hdef : j_QC = DirectSum.map _ := rfl
        rw [hdef, DirectSum.map_of, DirectSum.of_eq_same]
      have hQof : B_Q (DirectSum.of HQ p a) (DirectSum.of HQ q b)
          = rationalIntegration (DirectSum.of HQ (p + q)
            (T.singularCup ℚ (R := ModuleCat.of ℚ ℚ) (S := ModuleCat.of ℚ ℚ)
              (T := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) (N := ModuleCat.of ℚ ℚ)
              (P := ModuleCat.of ℚ ℚ) (MonoidalCategory.leftUnitor _).inv
              (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl a b)) := by
        show rationalIntegration (DirectSum.of HQ p a * DirectSum.of HQ q b) = _
        rw [DirectSum.of_mul_of]
        rfl
      have hQint : ∀ n (γ : HQ n),
          rationalIntegration (DirectSum.of HQ n γ)
          = if h : n = 2 * N then rationalTrace (h ▸ γ) else 0 := by
        intro n γ
        show rationalTrace ((DirectSum.of HQ n γ) (2 * N)) = _
        by_cases h : n = 2 * N
        · subst h
          simp [DirectSum.of_eq_same]
        · simp [h, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
      have hCint : ∀ n (δ : Cohomology ℂ T n),
          integration N Y (DirectSum.of (fun k => Cohomology ℂ T k) n δ)
          = if h : n = 2 * N then
             cohomologyEquivDualHomology ℂ T (2 * N) (h ▸ δ)
               (integralToComplexHomology X (2 * N) fundamentalClass)
            else 0 := by
        intro n δ
        have hint : ∀ v,
            integration N Y v
            = cohomologyEquivDualHomology ℂ T (2 * N) (v (2 * N))
              (integralToComplexHomology X (2 * N) fundamentalClass) := fun _ => rfl
        rw [hint]
        show cohomologyEquivDualHomology ℂ T (2 * N)
            ((DirectSum.of (fun k => Cohomology ℂ T k) n δ) (2 * N))
            (integralToComplexHomology X (2 * N) fundamentalClass) = _
        by_cases h : n = 2 * N
        · subst h
          simp [DirectSum.of_eq_same]
        · simp [h, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
      have hBval := (Classical.choose_spec (poincare_pairing N Y)).1
      have hBC_of : ∀ (p q : ℕ) (α : Cohomology ℂ T p) (β : Cohomology ℂ T q),
          B_C (DirectSum.of (fun k => Cohomology ℂ T k) p α)
            (DirectSum.of (fun k => Cohomology ℂ T k) q β)
          = integration N Y (DirectSum.of (fun k => Cohomology ℂ T k) (p + q)
              (e_C (p + q) (T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
                (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
                (P := ModuleCat.of ℂ ℂ) (MonoidalCategory.leftUnitor _).inv
                (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl
                ((e_C p).symm α) ((e_C q).symm β)))) := by
        exact hBval
      have hKey : ∀ (p q : ℕ) (a : HQ p) (b : HQ q) (h : p + q = 2 * N),
          cohomologyEquivDualHomology ℂ T (2 * N)
            (h ▸ e_C (p + q) (T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
              (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
              (P := ModuleCat.of ℂ ℂ) (MonoidalCategory.leftUnitor _).inv
              (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl
              ((e_C p).symm ((j_QC (DirectSum.of HQ p a)) p))
              ((e_C q).symm ((j_QC (DirectSum.of HQ q b)) q))))
            (integralToComplexHomology X (2 * N) fundamentalClass)
          = algebraMap ℚ ℂ (rationalTrace
              (h ▸ T.singularCup ℚ (R := ModuleCat.of ℚ ℚ) (S := ModuleCat.of ℚ ℚ)
                (T := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) (N := ModuleCat.of ℚ ℚ)
                (P := ModuleCat.of ℚ ℚ) (MonoidalCategory.leftUnitor _).inv
                (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl a b)) := by
        intro p q a b h
        rw [cup_compatibility N Y p q a b h]
        have : AlgebraicGeometry.Smooth Y.hom :=
          AlgebraicGeometry.SmoothOfRelativeDimension.smooth (n := N) (f := Y.hom)
        let γ : HQ (2 * N) := h ▸ T.singularCup ℚ
          (R := ModuleCat.of ℚ ℚ) (S := ModuleCat.of ℚ ℚ) (T := ModuleCat.of ℚ ℚ)
          (M := ModuleCat.of ℚ ℚ) (N := ModuleCat.of ℚ ℚ) (P := ModuleCat.of ℚ ℚ)
          (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
          p q (p + q) rfl a b
        let liftQ := actualComplexPointSingularCohomologyULiftIso Y ℚ (2 * N)
        let liftC := actualComplexPointSingularCohomologyULiftIso Y ℂ (2 * N)
        let γ' := liftQ.inv γ
        let δ' := ((rationalToComplexBettiCoefficients T).1.2.1 (2 * N)).hom γ'
        have hδ : (j_QC (DirectSum.of HQ (2 * N) γ)) (2 * N) =
            e_C (2 * N) (liftC.hom δ') := by
          have hdef : j_QC = DirectSum.map _ := rfl
          rw [hdef, DirectSum.map_of, DirectSum.of_eq_same]
          rfl
        change cohomologyEquivDualHomology ℂ T (2 * N)
          ((j_QC (DirectSum.of HQ (2 * N) γ)) (2 * N))
          (integralToComplexHomology X (2 * N) fundamentalClass) = algebraMap ℚ ℂ (rationalTrace γ)
        rw [hδ]
        obtain ⟨z, hz, hzCoeff⟩ := integral_homology_cycle_coordinates T (2 * N) fundamentalClass
        obtain ⟨zQ, hzQ, hzQChain⟩ := hzCoeff ℚ
        obtain ⟨zC, hzC, hzCChain⟩ := hzCoeff ℂ
        let LQ := T.singularCochainComplex (ModuleCat.of ℚ (ULift ℚ)) ℚ (ModuleCat.of ℚ (ULift ℚ))
        let LC := T.singularCochainComplex (ModuleCat.of ℂ (ULift ℂ)) ℂ (ModuleCat.of ℂ (ULift ℂ))
        obtain ⟨x, hx⟩ := LQ.moduleCat_homologyπ_surjective (2 * N) γ'
        obtain ⟨y, hy⟩ := LC.moduleCat_homologyπ_surjective (2 * N) δ'
        have hQ := betti_hc_ulift_evaluation_on_cycle Y ℚ (2 * N) x zQ z hzQChain
        have hC := betti_hc_ulift_evaluation_on_cycle Y ℂ (2 * N) y zC z hzCChain
        have hγ : liftQ.hom γ' = γ := ConcreteCategory.congr_hom liftQ.inv_hom_id γ
        rw [hx, hγ] at hQ
        rw [hy] at hC
        change (SingularChainComplex ℚ T).homologyπ (2 * N) zQ = fundamentalClass_Q at hzQ
        change (SingularChainComplex ℂ T).homologyπ (2 * N) zC =
          integralToComplexHomology X (2 * N) fundamentalClass at hzC
        change cohomologyEquivDualHomology ℚ T (2 * N) (e_Q (2 * N) γ)
          ((SingularChainComplex ℚ T).homologyπ (2 * N) zQ) = _ at hQ
        change cohomologyEquivDualHomology ℂ T (2 * N) (e_C (2 * N) (liftC.hom δ'))
          ((SingularChainComplex ℂ T).homologyπ (2 * N) zC) = _ at hC
        change _ = algebraMap ℚ ℂ
          (cohomologyEquivDualHomology ℚ T (2 * N) (e_Q (2 * N) γ) fundamentalClass_Q)
        rw [← hzQ, ← hzC, hQ, hC]
        exact kronecker_evaluation_coefficient_compatibility Y N z hz γ' δ' x y hx hy rfl
      rw [hj_of p a, hj_of q b, hBC_of, hQof, hQint, hCint]
      by_cases h : p + q = 2 * N
      · simp [h]
        exact hKey p q a b h
      · simp [h]
    have hzero1 : ∀ β : V_Q, B_C (j_QC (0 : V_Q)) (j_QC β) = algebraMap ℚ ℂ (B_Q (0 : V_Q) β) := by
      intro β
      have h1 : B_Q (0 : V_Q) β = 0 := by
        show rationalIntegration ((0 : V_Q) * β) = 0
        rw [zero_mul, map_zero]
      have h2 : j_QC (0 : V_Q) = (0 : V_C) := map_zero j_QC
      rw [h1, h2]
      simp [map_zero]
    have hzero2 : ∀ α : V_Q, B_C (j_QC α) (j_QC (0 : V_Q)) = algebraMap ℚ ℂ (B_Q α (0 : V_Q)) := by
      intro α
      have h1 : B_Q α (0 : V_Q) = 0 := by
        show rationalIntegration (α * (0 : V_Q)) = 0
        rw [mul_zero, map_zero]
      have h2 : j_QC (0 : V_Q) = (0 : V_C) := map_zero j_QC
      rw [h1, h2]
      simp [map_zero]
    induction α using DirectSum.induction_on with
    | zero => exact hzero1 β
    | of p a =>
      induction β using DirectSum.induction_on with
      | zero => exact hzero2 _
      | of q b => exact hHom p q a b
      | add β₁ β₂ ih₁ ih₂ => rw [hJ, hBC2, hBQ2, hAlg, ih₁, ih₂]
    | add α₁ α₂ ih₁ ih₂ => rw [hJ, hBC1, hBQ1, hAlg, ih₁, ih₂]

end HodgeAtoms
