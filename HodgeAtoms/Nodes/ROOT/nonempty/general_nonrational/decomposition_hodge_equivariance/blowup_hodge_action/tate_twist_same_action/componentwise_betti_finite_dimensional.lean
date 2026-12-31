module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_deRham_complexification_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.Bigrading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.betti_degree_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.degreewise_betti_finite_dimensional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.ModelTheory.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.AlgebraicTopology.TopologicalSimplex
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Category.TopCat.Limits.Basic

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular
open TauCeti TauCeti.Hodge HodgeAtoms.CircleAction HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct

namespace HodgeAtoms.TwistInvariance

section

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

/-- For a smooth projective scheme `X` over `Spec ℂ`, the total rational singular cohomology
of `X(ℂ)` is finite-dimensional over `ℚ`. -/
@[blueprint "componentwise_betti_finite_dimensional"]
theorem componentwiseBettiFiniteDimensional (X : Over (Spec (CommRingCat.of ℂ)))
    [Smooth X.hom] [IsProjective X.hom] :
    FiniteDimensional ℚ
      (⨁ k : ℕ, (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)) := by
  classical
  by_cases h : Nonempty X.left
  · have : IsProper X.hom := inferInstance
    have hne : Nonempty X.left := h
    let T := TopCat.of (ComplexPoint X)
    let e : ∀ k : ℕ, (AlgebraicTopology.Singular.Cohomology ℚ T k : Type) ≃ₗ[ℚ]
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op T) := fun k =>
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
        (bettiHcCochainIso ℚ T).symm).toLinearEquiv.trans
        (actualComplexPointSingularCohomologyULiftIso X ℚ k).symm.toLinearEquiv
    have hfin : ∀ k, FiniteDimensional ℚ (AlgebraicTopology.Singular.Cohomology ℚ T k : Type) :=
      fun k =>
        have := finiteDimensional_smoothProjectiveRationalBetti.{0} X hne k
        LinearEquiv.finiteDimensional (e k).symm
    obtain ⟨N, hN⟩ := smoothProjectiveComplexBettiDegreeSupport.{0} X hne
    have hzero : ∀ k, N < k → Subsingleton (AlgebraicTopology.Singular.Cohomology ℚ T k : Type) :=
      fun k hk => have := hN k hk; (e k).toEquiv.subsingleton
    let S : Finset ℕ := Finset.range (N + 1)
    let W : Submodule ℚ (⨁ k : ℕ, (AlgebraicTopology.Singular.Cohomology ℚ T k : Type)) :=
      S.sup fun k => LinearMap.range (DirectSum.lof ℚ ℕ
        (fun k => (AlgebraicTopology.Singular.Cohomology ℚ T k : Type)) k)
    have : FiniteDimensional ℚ W := by
      apply Submodule.finiteDimensional_finset_sup
    have htop : W = ⊤ := by
      rw [eq_top_iff]
      intro x _
      induction x using DirectSum.induction_on with
      | zero => exact W.zero_mem
      | of k y =>
        by_cases hk : k ∈ S
        · exact (Finset.le_sup (f := fun k => LinearMap.range (DirectSum.lof ℚ ℕ
            (fun k => (AlgebraicTopology.Singular.Cohomology ℚ T k : Type)) k)) hk) ⟨y, rfl⟩
        · have : N < k := by simpa [S, Nat.lt_succ_iff] using hk
          have := hzero k this
          rw [Subsingleton.elim y 0, map_zero]
          exact W.zero_mem
      | add a b ha hb => exact W.add_mem (ha trivial) (hb trivial)
    exact Module.Finite.of_surjective W.subtype (by
      intro x
      exact ⟨⟨x, htop ▸ Submodule.mem_top⟩, rfl⟩)
  · have hempty : IsEmpty X.left := not_nonempty_iff.mp h
    have hc : IsEmpty (ComplexPoint X) := by
      obtain ⟨z⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of ℂ)))
      exact ⟨fun w => IsEmpty.false (w.left z)⟩
    haveI : IsEmpty ↥(TopCat.of (ComplexPoint X)) := hc
    have hsub : ∀ k, Subsingleton
        (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type) := by
      intro k
      let T := TopCat.of (ComplexPoint X)
      have hT : TotallyDisconnectedSpace T := ⟨fun t _ _ x _ y _ => (IsEmpty.false x).elim⟩
      have hhom : Subsingleton (AlgebraicTopology.Singular.Homology ℚ T k : Type) := by
        cases k with
        | zero =>
          let e := AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace
            (ModuleCat ℚ) (ModuleCat.of ℚ ℚ) T
          have hcop : CategoryTheory.Limits.IsZero (∐ fun _ : T ↦ ModuleCat.of ℚ ℚ) := by
            have hinit : CategoryTheory.Limits.IsInitial (∐ fun _ : T ↦ ModuleCat.of ℚ ℚ) :=
              CategoryTheory.Limits.IsInitial.ofUniqueHom
                (fun Y => CategoryTheory.Limits.Sigma.desc (fun i => (IsEmpty.false i).elim))
                (fun Y m => by ext i; exact (IsEmpty.false i).elim)
            exact hinit.isZero
          exact ModuleCat.subsingleton_of_isZero (hcop.of_iso e)
        | succ k =>
          exact ModuleCat.subsingleton_of_isZero
            (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
              (ModuleCat ℚ) (k + 1) (ModuleCat.of ℚ ℚ) T (by simp))
      have hdual : Subsingleton (Module.Dual ℚ (AlgebraicTopology.Singular.Homology ℚ T k)) := by
        constructor
        intro f g
        ext x
        have hx : x = 0 := Subsingleton.elim x 0
        simp [hx]
      exact ⟨fun a b =>
        (AlgebraicTopology.Singular.cohomologyEquivDualHomology ℚ T k).injective
          (Subsingleton.elim _ _)⟩
    haveI : Subsingleton
        (⨁ k : ℕ, (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)) :=
      inferInstance
    exact inferInstance

end

end HodgeAtoms.TwistInvariance
