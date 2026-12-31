module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.fundamental_solution_equivariance.poincare_base_change_nondegenerate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison_unique
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.multilinear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.fixed_class_polynomiality

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

theorem integral_mul_eq_chosenPoincarePairing (Y : SmoothProjectiveComplexVariety) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let eQ : ∀ j, H j ≃ₗ[ℚ] AlgebraicTopology.Singular.Cohomology ℚ TY j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) TY))).toLinearEquiv
    let integral : (⨁ r : ℕ, H r) →ₗ[ℚ] ℚ :=
      (rationalIntegration N Y.over).comp (DirectSum.congrLinearEquiv eQ).toLinearMap
    ∀ a b : (⨁ r : ℕ, H r),
      integral (a * b) =
        (Classical.choose (poincare_pairing_hodge_circle_invariance N Y.over)) a b := by
  intro TY H N eQ integral a b
  have hchoose :
      Classical.choose (betti_hc_cochain_comparison ℚ) TY = bettiHcCochainIso ℚ TY :=
    betti_hc_cochain_comparison_unique ℚ TY _
      (fun j φ => (Classical.choose_spec (betti_hc_cochain_comparison ℚ)).1 TY j φ)
  have heQ : eQ = fun j => (cochainModelComparison ℚ TY j).symm.toLinearEquiv := by
    funext j
    apply LinearEquiv.ext
    intro γ
    rw [cochainModelComparison_eq_homologyMapIso]
    show HomologicalComplex.homologyMap
        (Classical.choose (betti_hc_cochain_comparison ℚ) TY).hom j γ =
      HomologicalComplex.homologyMap (bettiHcCochainIso ℚ TY).hom j γ
    rw [hchoose]
  have hspec := (Classical.choose_spec (poincare_pairing_hodge_circle_invariance N Y.over)).1
  have hInt : integral (a * b) =
      (HodgeAtoms.rationalIntegration N Y.over).comp
        (DirectSum.congrLinearEquiv
          (fun j => (cochainModelComparison ℚ TY j).symm.toLinearEquiv)).toLinearMap (a * b) := by
    dsimp only [integral]
    rw [heQ]
  rw [hInt]
  exact (hspec a b).symm

theorem integral_mul_nondegenerate (Y : SmoothProjectiveComplexVariety) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let eQ : ∀ j, H j ≃ₗ[ℚ] AlgebraicTopology.Singular.Cohomology ℚ TY j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) TY))).toLinearEquiv
    let integral : (⨁ r : ℕ, H r) →ₗ[ℚ] ℚ :=
      (rationalIntegration N Y.over).comp (DirectSum.congrLinearEquiv eQ).toLinearMap
    (∀ x : (⨁ r : ℕ, H r), (∀ y, integral (x * y) = 0) → x = 0) ∧
      (∀ y : (⨁ r : ℕ, H r), (∀ x, integral (x * y) = 0) → y = 0) := by
  intro TY H N eQ integral
  let BQ := Classical.choose (poincare_pairing_hodge_circle_invariance N Y.over)
  have hpair : ∀ a b : (⨁ r : ℕ, H r), integral (a * b) = BQ a b := by
    intro a b
    exact integral_mul_eq_chosenPoincarePairing Y a b
  have hnd := poincare_base_change_nondegenerate Y
  have hleftC : ∀ x : ℂ ⊗[ℚ] (⨁ r : ℕ, H r),
      (∀ y : ℂ ⊗[ℚ] (⨁ r : ℕ, H r),
        (LinearMap.BilinForm.baseChange ℂ BQ) x y = 0) → x = 0 := by
    intro x hx
    exact hnd.1 x hx
  have hrightC : ∀ y : ℂ ⊗[ℚ] (⨁ r : ℕ, H r),
      (∀ x : ℂ ⊗[ℚ] (⨁ r : ℕ, H r),
        (LinearMap.BilinForm.baseChange ℂ BQ) x y = 0) → y = 0 := by
    intro y hy
    exact hnd.2 y hy
  have hinj : Function.Injective (TensorProduct.mk ℚ ℂ (⨁ r : ℕ, H r) 1) :=
    Module.FaithfullyFlat.tensorProduct_mk_injective (⨁ r : ℕ, H r)
  constructor
  · intro x hx
    have hzero : ∀ yc : ℂ ⊗[ℚ] (⨁ r : ℕ, H r),
        (LinearMap.BilinForm.baseChange ℂ BQ) ((1 : ℂ) ⊗ₜ[ℚ] x) yc = 0 := by
      intro yc
      induction yc using TensorProduct.inductionOn with
      | add y z hy hz => simp [map_add, hy, hz]
      | tmul w y =>
          rw [LinearMap.BilinForm.baseChange_tmul]
          have hxy : BQ x y = 0 := by
            rw [← hpair x y]
            exact hx y
          simp [hxy]
    have hzero1 := hleftC _ hzero
    exact hinj (by simpa using hzero1)
  · intro y hy
    have hzero : ∀ xc : ℂ ⊗[ℚ] (⨁ r : ℕ, H r),
        (LinearMap.BilinForm.baseChange ℂ BQ) xc ((1 : ℂ) ⊗ₜ[ℚ] y) = 0 := by
      intro xc
      induction xc using TensorProduct.inductionOn with
      | add x z hx hz => simp [map_add, hx, hz]
      | tmul w x =>
          rw [LinearMap.BilinForm.baseChange_tmul]
          have hxy : BQ x y = 0 := by
            rw [← hpair x y]
            exact hy x
          simp [hxy]
    have hzero1 := hrightC _ hzero
    exact hinj (by simpa using hzero1)

theorem leftDual_homogeneous (Y : SmoothProjectiveComplexVariety) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let eQ : ∀ j, H j ≃ₗ[ℚ] AlgebraicTopology.Singular.Cohomology ℚ TY j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) TY))).toLinearEquiv
    let integral : (⨁ r : ℕ, H r) →ₗ[ℚ] ℚ :=
      (rationalIntegration N Y.over).comp (DirectSum.congrLinearEquiv eQ).toLinearMap
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (T : Module.Basis ι ℚ (⨁ r : ℕ, H r)) (Tdual : ι → ⨁ r : ℕ, H r),
      (∀ e, ∃ r, ∃ x : H r, T e = DirectSum.of H r x) →
      (∀ e f, integral (Tdual e * T f) = if e = f then 1 else 0) →
      ∀ e : ι, ∃ d : ℕ, ∃ x : H d, Tdual e = DirectSum.of H d x := by
  intro TY H N eQ integral ι _F _D T Tdual hT hdual e
  classical
  have hleft : ∀ x : (⨁ r : ℕ, H r),
      (∀ y, integral (x * y) = 0) → x = 0 :=
    (integral_mul_nondegenerate Y).1
  have hhom : ∀ (k : ℕ) (z : H k), k ≠ 2 * N →
      integral (DirectSum.of H k z) = 0 := by
    intro k z hk
    have hcomp : DirectSum.component ℚ ℕ
        (fun i => AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) i)
        (2 * N)
        (DirectSum.of (β := fun i =>
          AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) i)
          k (eQ k z)) = 0 := by
      change (DirectSum.of (β := fun i =>
        AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) i)
        k (eQ k z)) (2 * N) = 0
      rw [DirectSum.of_apply]
      simp [hk]
    dsimp only [integral]
    simp only [LinearMap.comp_apply, DirectSum.congrLinearEquiv_toLinearMap,
      DirectSum.lmap_of]
    show rationalIntegration N Y.over
      (DirectSum.of (β := fun i =>
        AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) i)
        k (eQ k z)) = 0
    simp only [rationalIntegration, LinearMap.comp_apply, hcomp, map_zero]
  obtain ⟨r_e, x_e, hTe⟩ := hT e
  have hr_ne : Tdual e ≠ 0 := by
    intro hzero
    have h1 := hdual e e
    rw [ite_eq_left rfl] at h1
    rw [hzero, zero_mul, map_zero] at h1
    norm_num at h1
  have hdecomp : Tdual e =
      ∑ r ∈ (Tdual e).support, DirectSum.of H r ((Tdual e) r) :=
    (DirectSum.sum_support_of (Tdual e)).symm
  have hsingle : ∀ r ∈ (Tdual e).support, r = 2 * N - r_e := by
    intro r hr
    have hcomp_ne : (Tdual e) r ≠ 0 := (DFinsupp.mem_support_iff).mp hr
    let u_r : ⨁ i : ℕ, H i := DirectSum.of H r ((Tdual e) r)
    have hu_r_ne : u_r ≠ 0 := by
      intro hzero
      apply hcomp_ne
      have h := congrArg (fun z : ⨁ i : ℕ, H i => z r) hzero
      simpa [u_r, DirectSum.of_eq_same] using h
    have hex : ∃ y : ⨁ i : ℕ, H i, integral (u_r * y) ≠ 0 := by
      by_contra h
      have hall : ∀ y : ⨁ i : ℕ, H i, integral (u_r * y) = 0 := by
        intro y
        by_contra hy
        exact h ⟨y, hy⟩
      have hu0 : u_r = 0 := hleft u_r hall
      exact hu_r_ne hu0
    obtain ⟨y, hy⟩ := hex
    have hy_exp : integral (u_r * y) =
        ∑ f : ι, T.repr y f * integral (u_r * T f) := by
      conv_lhs => rw [← T.sum_repr y]
      rw [Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro f _
      rw [Algebra.mul_smul_comm ((T.repr y) f) u_r (T f), map_smul]
      simp [smul_eq_mul]
    have hsome : ∃ f : ι, T.repr y f * integral (u_r * T f) ≠ 0 := by
      by_contra h
      have hsum0 : (∑ f : ι, T.repr y f * integral (u_r * T f)) = 0 := by
        apply Finset.sum_eq_zero
        intro f _
        by_contra hne
        exact h ⟨f, hne⟩
      exact hy (hy_exp.trans hsum0)
    obtain ⟨f, hfprod⟩ := hsome
    have hfne : integral (u_r * T f) ≠ 0 := (mul_ne_zero_iff.mp hfprod).2
    obtain ⟨r_f, x_f, hTf⟩ := hT f
    have hdeg_eq : r + r_f = 2 * N := by
      by_contra hne
      have hzero : integral (u_r * T f) = 0 := by
        rw [hTf, DirectSum.of_mul_of]
        exact hhom (r + r_f) _ hne
      exact hfne hzero
    have hExpand : Tdual e * T f =
        ∑ s ∈ (Tdual e).support,
          (DirectSum.of H s ((Tdual e) s)) * T f := by
      conv_lhs => rw [hdecomp, Finset.sum_mul]
    have hIntExp : integral (Tdual e * T f) =
        ∑ s ∈ (Tdual e).support,
          integral (DirectSum.of H s ((Tdual e) s) * T f) := by
      conv_lhs => rw [hExpand]
      rw [map_sum]
    have hcollapse : (∑ s ∈ (Tdual e).support,
          integral (DirectSum.of H s ((Tdual e) s) * T f)) =
        integral (u_r * T f) := by
      rw [Finset.sum_eq_single_of_mem r hr]
      intro s hs hsr
      have hsne : s + r_f ≠ 2 * N := by omega
      rw [hTf, DirectSum.of_mul_of]
      exact hhom (s + r_f) _ hsne
    have hIntEq : integral (Tdual e * T f) = integral (u_r * T f) :=
      hIntExp.trans hcollapse
    have hef : e = f := by
      by_contra hne
      have h0 : integral (Tdual e * T f) = 0 := by
        rw [hdual e f, ite_eq_right hne]
      exact hfne (hIntEq.symm.trans h0)
    have hTf_eq : T e = DirectSum.of H r_f x_f := by
      rw [hef]
      exact hTf
    have hrf : r_f = r_e := by
      by_contra hne
      have hcomp := congrArg (fun z : ⨁ i : ℕ, H i => z r_f) (hTf_eq.symm.trans hTe)
      have hleftcomp : (DirectSum.of H r_f x_f) r_f = x_f :=
        DirectSum.of_eq_same r_f x_f
      have hrightcomp : (DirectSum.of H r_e x_e) r_f = 0 :=
        DirectSum.of_eq_of_ne (β := H) r_e r_f x_e hne
      have hz : x_f = 0 := by
        rw [← hleftcomp, hcomp, hrightcomp]
      apply T.ne_zero e
      simp [hTf_eq, hz]
    rw [← hrf]
    omega
  have hsupp_ne : (Tdual e).support.Nonempty := by
    by_contra hne
    have hemp : (Tdual e).support = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun r hr => hne ⟨r, hr⟩)
    apply hr_ne
    rw [hdecomp, hemp]
    simp
  obtain ⟨r0, hr0⟩ := hsupp_ne
  have hsupp_eq : (Tdual e).support = {2 * N - r_e} := by
    ext s
    constructor
    · intro hs
      exact Finset.mem_singleton.mpr (hsingle s hs)
    · intro hs
      rw [Finset.mem_singleton] at hs
      have hseq : s = r0 := by rw [hs, ← hsingle r0 hr0]
      rw [hseq]
      exact hr0
  refine ⟨2 * N - r_e, (Tdual e) (2 * N - r_e), ?_⟩
  calc Tdual e = ∑ r ∈ (Tdual e).support, DirectSum.of H r ((Tdual e) r) := hdecomp
    _ = DirectSum.of H (2 * N - r_e) ((Tdual e) (2 * N - r_e)) := by
      rw [hsupp_eq, Finset.sum_singleton]

theorem dualBasis_contraction_eq_integral (Y : SmoothProjectiveComplexVariety) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let eQ : ∀ j, H j ≃ₗ[ℚ] AlgebraicTopology.Singular.Cohomology ℚ TY j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) TY))).toLinearEquiv
    let integral : (⨁ r : ℕ, H r) →ₗ[ℚ] ℚ :=
      (rationalIntegration N Y.over).comp (DirectSum.congrLinearEquiv eQ).toLinearMap
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (T : Module.Basis ι ℚ (⨁ r : ℕ, H r)) (Tdual : ι → ⨁ r : ℕ, H r),
      (∀ e f, integral (Tdual e * T f) = if e = f then 1 else 0) →
      ∀ u v : (⨁ r : ℕ, H r),
        (∑ e : ι, integral (u * T e) * integral (Tdual e * v)) =
          integral (u * v) := by
  intro TY H N eQ integral ι _F _D T Tdual hdual u v
  have hcoeff : ∀ (e : ι) (w : ⨁ r : ℕ, H r),
      integral (Tdual e * w) = T.repr w e := by
    intro e w
    conv_lhs => rw [← T.sum_repr w]
    rw [Finset.mul_sum, map_sum]
    trans ∑ f : ι, T.repr w f * (if e = f then 1 else 0)
    · apply Finset.sum_congr rfl
      intro f _
      rw [Algebra.mul_smul_comm (T.repr w f) (Tdual e) (T f), map_smul]
      rw [smul_eq_mul, hdual e f]
    · rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
      · simp
      · intro f _ hfe
        have hne : ¬ e = f := fun h => hfe h.symm
        rw [ite_eq_right hne, mul_zero]
  have hexp : ∀ w : (⨁ r : ℕ, H r),
      w = ∑ e : ι, integral (Tdual e * w) • T e := by
    intro w
    conv_lhs => rw [← T.sum_repr w]
    apply Finset.sum_congr rfl
    intro e _
    rw [hcoeff e w]
  have hcalc : integral (u * v) =
      ∑ e : ι, integral (u * T e) * integral (Tdual e * v) := by
    conv_lhs => rw [hexp v]
    rw [Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [Algebra.mul_smul_comm (integral (Tdual e * v)) u (T e), map_smul,
      smul_eq_mul, mul_comm]
  exact hcalc.symm

theorem descendantCorrelators_one_update_add
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) (α : Fin n → ⨁ r : ℕ,
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r))
    (x y : ⨁ r : ℕ,
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) :
    (descendantCorrelators Y n b).1 β (Function.update α i (x + y)) =
      (descendantCorrelators Y n b).1 β (Function.update α i x) +
        (descendantCorrelators Y n b).1 β (Function.update α i y) := by
  classical
  obtain ⟨F, hF⟩ := descendantCorrelators_one_multilinear Y n b β
  simp only [← hF]
  exact F.map_update_add α i x y

theorem descendantCorrelators_one_update_smul
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) (α : Fin n → ⨁ r : ℕ,
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r))
    (c : ℚ) (x : ⨁ r : ℕ,
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) :
    (descendantCorrelators Y n b).1 β (Function.update α i (c • x)) =
      c * (descendantCorrelators Y n b).1 β (Function.update α i x) := by
  classical
  obtain ⟨F, hF⟩ := descendantCorrelators_one_multilinear Y n b β
  simp only [← hF]
  simp [smul_eq_mul]

theorem descendantCorrelators_one_update_sum
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) (α : Fin n → ⨁ r : ℕ,
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r))
    {κ : Type*} (s : Finset κ)
    (f : κ → ⨁ r : ℕ,
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) :
    (descendantCorrelators Y n b).1 β (Function.update α i (∑ k ∈ s, f k)) =
      ∑ k ∈ s, (descendantCorrelators Y n b).1 β (Function.update α i (f k)) := by
  classical
  obtain ⟨F, hF⟩ := descendantCorrelators_one_multilinear Y n b β
  simp only [← hF]
  exact F.map_update_sum s i f α

theorem descendantCorrelators_one_eq_zero_of_homogeneous_degree
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (e : Fin n → ℕ)
    (a : ∀ i, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (e i)))
    (hdeg : ((∑ i, e i : ℕ) : ℤ) ≠ 2 * descendantCycleDim Y n b β) :
    (descendantCorrelators Y n b).1 β
        (fun i => DirectSum.of _ (e i) (a i)) = 0 := by
  classical
  by_cases hneg : descendantCycleDim Y n b β < 0
  · exact descendantCorrelators_one_apply_neg Y n b β _ hneg
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hneg)
    rw [descendantCorrelators_one_apply_ofNat Y n b β _ k hk]
    have hne : 2 * k ≠ ∑ i, e i := by
      intro h
      apply hdeg
      rw [hk]
      omega
    have hcomp := externalCupProduct_component_eq_zero ℚ n
      (Stack.schemePowerProjTop Y.over n) e a (2 * k) hne
    rw [hcomp]
    simp

theorem leftDual_unique (Y : SmoothProjectiveComplexVariety) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let eQ : ∀ j, H j ≃ₗ[ℚ] AlgebraicTopology.Singular.Cohomology ℚ TY j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) TY))).toLinearEquiv
    let integral : (⨁ r : ℕ, H r) →ₗ[ℚ] ℚ :=
      (rationalIntegration N Y.over).comp (DirectSum.congrLinearEquiv eQ).toLinearMap
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (T : Module.Basis ι ℚ (⨁ r : ℕ, H r)) (Tdual Tdual' : ι → ⨁ r : ℕ, H r),
      (∀ e, ∃ r, ∃ x : H r, T e = DirectSum.of H r x) →
      (∀ e f, integral (Tdual e * T f) = if e = f then 1 else 0) →
      (∀ e f, integral (Tdual' e * T f) = if e = f then 1 else 0) →
      ∀ e : ι, Tdual e = Tdual' e := by
  intro TY H N eQ integral ι _F _D T Tdual Tdual' hT hd hd' e
  classical
  have hleft : ∀ x : (⨁ r : ℕ, H r),
      (∀ y, integral (x * y) = 0) → x = 0 :=
    (integral_mul_nondegenerate Y).1
  let D : ⨁ r : ℕ, H r := Tdual e - Tdual' e
  have hD : D = 0 := by
    apply hleft D
    intro y
    have hlin : integral (D * y) =
        ∑ f : ι, T.repr y f * integral (D * T f) := by
      conv_lhs => rw [← T.sum_repr y]
      rw [Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro f _
      rw [Algebra.mul_smul_comm (T.repr y f) D (T f), map_smul]
      simp [smul_eq_mul]
    have hterm : ∀ f : ι, integral (D * T f) = 0 := by
      intro f
      dsimp only [D]
      rw [sub_mul, map_sub, hd e f, hd' e f, sub_self]
    rw [hlin]
    apply Finset.sum_eq_zero
    intro f _
    rw [hterm f, mul_zero]
  exact sub_eq_zero.mp hD

end HodgeAtoms
