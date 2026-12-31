module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.dual_basis

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- Rational integration of a homogeneous class of degree different from the fundamental degree
`2 * dim Y` vanishes. -/
theorem integral_of_eq_zero (Y : SmoothProjectiveComplexVariety) :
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
    ∀ (k : ℕ) (z : H k), k ≠ 2 * N → integral (DirectSum.of H k z) = 0 := by
  intro TY H N eQ integral k z hk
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

/-- The left dual of a homogeneous basis vector is homogeneous of the complementary degree:
if `T e` has degree `r` and `Tdual e` has degree `r'`, then `r + r' = 2 * dim Y`. -/
theorem leftDual_degree_add (Y : SmoothProjectiveComplexVariety) :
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
      ∀ e : ι, ∃ (r r' : ℕ) (x : H r) (y : H r'),
        T e = DirectSum.of H r x ∧ Tdual e = DirectSum.of H r' y ∧
          r + r' = 2 * N := by
  intro TY H N eQ integral ι _F _D T Tdual hT hdual e
  obtain ⟨r, x, hTe⟩ := hT e
  obtain ⟨r', y, hTd⟩ := leftDual_homogeneous Y T Tdual hT hdual e
  have hone : integral (Tdual e * T e) = 1 := by
    rw [hdual e e]
    simp
  have hsum : r + r' = 2 * N := by
    by_contra hne
    have hzero : integral (Tdual e * T e) = 0 := by
      rw [hTd, hTe, DirectSum.of_mul_of]
      exact integral_of_eq_zero Y (r' + r) _ (by omega)
    rw [hone] at hzero
    exact one_ne_zero hzero
  exact ⟨r, r', x, y, hTe, hTd, hsum⟩

/-- Expansion of any element of the total rational cohomology in a finite homogeneous basis
`T` with respect to the left Poincare dual family `Tdual`. -/
theorem basis_expansion (Y : SmoothProjectiveComplexVariety) :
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
      ∀ u : (⨁ r : ℕ, H r),
        u = ∑ e : ι, integral (Tdual e * u) • T e := by
  intro TY H N eQ integral ι _F _D T Tdual hdual u
  classical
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
  calc u = ∑ i : ι, T.repr u i • T i := (T.sum_repr u).symm
    _ = ∑ e : ι, integral (Tdual e * u) • T e := by
      apply Finset.sum_congr rfl
      intro e _
      rw [hcoeff e u]

/-- Expansion of any element of the total rational cohomology in the left dual family `Tdual`,
with coefficients given by pairing against the original basis `T`. -/
theorem dualFamily_expansion (Y : SmoothProjectiveComplexVariety) :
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
      ∀ v : (⨁ r : ℕ, H r),
        v = ∑ e : ι, integral (v * T e) • Tdual e := by
  intro TY H N eQ integral ι _F _D T Tdual hdual v
  classical
  let w : ⨁ r : ℕ, H r := ∑ e : ι, integral (v * T e) • Tdual e
  have hpair_basis : ∀ f : ι, integral (w * T f) = integral (v * T f) := by
    intro f
    dsimp only [w]
    rw [Finset.sum_mul, map_sum]
    calc ∑ e : ι, integral ((integral (v * T e) • Tdual e) * T f)
        = ∑ e : ι, integral (v * T e) * (if e = f then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro e _
          rw [smul_mul_assoc, map_smul, hdual e f, smul_eq_mul]
      _ = integral (v * T f) := by
          rw [Finset.sum_eq_single_of_mem f (Finset.mem_univ f)]
          · simp
          · intro e _ hef
            rw [ite_eq_right hef, mul_zero]
  have hpair_all : ∀ x : (⨁ r : ℕ, H r), integral (w * x) = integral (v * x) := by
    intro x
    conv_lhs => rw [← T.sum_repr x]
    conv_rhs => rw [← T.sum_repr x]
    rw [Finset.mul_sum, Finset.mul_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [Algebra.mul_smul_comm (T.repr x f) w (T f), map_smul,
      Algebra.mul_smul_comm (T.repr x f) v (T f), map_smul]
    rw [hpair_basis f]
  have hzero : w - v = 0 := by
    apply (integral_mul_nondegenerate Y).1 (w - v)
    intro y
    have hsub : integral ((w - v) * y) = integral (w * y) - integral (v * y) := by
      rw [sub_mul, map_sub]
    rw [hsub, hpair_all y, sub_self]
  exact (sub_eq_zero.mp hzero).symm

/-- Expanding one insertion of a fixed-class descendant correlator in a homogeneous finite basis
using the left Poincare dual family. -/
theorem descendantCorrelators_one_eq_sum_basis
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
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
      ∀ (i : Fin n) (α : Fin n → ⨁ r : ℕ, H r) (u : ⨁ r : ℕ, H r),
        (descendantCorrelators Y n b).1 β (Function.update α i u) =
          ∑ e : ι, integral (Tdual e * u) *
            (descendantCorrelators Y n b).1 β (Function.update α i (T e)) := by
  intro TY H N eQ integral ι _F _D T Tdual hdual i α u
  classical
  have hexp : u = ∑ e : ι, integral (Tdual e * u) • T e :=
    basis_expansion Y T Tdual hdual u
  conv_lhs => rw [hexp]
  rw [descendantCorrelators_one_update_sum Y n b β i α Finset.univ
    (fun e => integral (Tdual e * u) • T e)]
  apply Finset.sum_congr rfl
  intro e _
  exact descendantCorrelators_one_update_smul Y n b β i α
    (integral (Tdual e * u)) (T e)

end HodgeAtoms
