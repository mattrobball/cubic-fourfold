module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.span_le_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.FieldTheory.IsRealClosed.Real
public import TauCeti.AlgebraicTopology.TopologicalSimplex

public section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry
open scoped DirectSum TensorProduct

/-- For any smooth projective scheme `X` over `ℂ` with total rational Betti cohomology `H`
and its componentwise rational Hodge structure `D`, let `Fix ⊆ ℂ ⊗ H` be the subspace fixed
by every complex point of the Hodge group, and let the rational fixed subspace be the rational
vectors `x` with `1 ⊗ x ∈ Fix`. Under the comparison `e` of `ℂ ⊗ H` with complex singular
cohomology: a rational vector is fixed iff its class lies in the diagonal sum of the
componentwise Hodge pieces `⊕_p H^{p,p}(X)`; iff its class lies in the complex span `A`
of the rational diagonal classes (so the rational fixed vectors are exactly the rational
Hodge classes); `Fix` is the complex span of the rational fixed vectors; and `e(Fix) = A`.
On an integral component the diagonal pieces agree with the geometric `H^{p,q}` and with the
rational Hodge classes of `hodge_classes`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace"]
theorem hodgeGroup_fixedSubspace (X : Over (Spec (CommRingCat.of ℂ)))
    [Smooth X.hom] [IsProjective X.hom] :
    let T := TopCat.of (ComplexPoint X)
    let H : Type := ⨁ k : ℕ, (AlgebraicTopology.Singular.Cohomology ℚ T k : Type)
    let HC : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
    letI : FiniteDimensional ℚ H :=
      (TwistInvariance.componentwiseBettiHodgeFacts X).1
    let D := TwistInvariance.smoothProjectiveBettiHodgeStructure X
    let liftRational := DirectSum.congrLinearEquiv fun k : ℕ =>
      let rawToTauCeti :=
        (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
          (bettiHcCochainIso ℚ T).symm
      rawToTauCeti.toLinearEquiv.trans
        (actualComplexPointSingularCohomologyULiftIso X ℚ k).symm.toLinearEquiv
    let e : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ HC :=
      (liftRational.baseChange ℚ ℂ _ _).trans
        (smoothProjectiveTotalBettiCoefficientComparison X).1
    let piece : ℤ → ℤ → Submodule ℂ (DirectSum ℕ HC) := fun p q =>
      (D.piece (p, q)).map e.toLinearMap
    let Fix := Offline.hodgeGroupComplexFixedSubspace H D
    let ratFix : Set H := {x | (1 : ℂ) ⊗ₜ[ℚ] x ∈ Fix}
    let A : Submodule ℂ (DirectSum ℕ HC) :=
      Submodule.span ℂ (Set.range fun x : {x : H // e ((1 : ℂ) ⊗ₜ[ℚ] x) ∈ ⨆ p : ℤ, piece p p} =>
        e ((1 : ℂ) ⊗ₜ[ℚ] (x : H)))
    (∀ x : H, x ∈ ratFix ↔ e ((1 : ℂ) ⊗ₜ[ℚ] x) ∈ ⨆ p : ℤ, piece p p) ∧
    (∀ x : H, x ∈ ratFix ↔ e ((1 : ℂ) ⊗ₜ[ℚ] x) ∈ A) ∧
    Fix = Submodule.span ℂ ((fun x : H => (1 : ℂ) ⊗ₜ[ℚ] x) '' ratFix) ∧
    Fix.map e.toLinearMap = A := by
  intro T H HC D liftRational e piece Fix ratFix A
  let _ : FiniteDimensional ℚ H := (TwistInvariance.componentwiseBettiHodgeFacts X).1
  have hmemFix : ∀ y : ℂ ⊗[ℚ] H, e y ∈ Fix.map e.toLinearMap ↔ y ∈ Fix := by
    intro y
    constructor
    · rintro ⟨y', hy', hyy⟩
      have : y' = y := e.injective hyy
      exact this ▸ hy'
    · intro hy
      exact ⟨y, hy, rfl⟩
  have hmemDiag : ∀ x : H,
      ((1 : ℂ) ⊗ₜ[ℚ] x ∈ ⨆ p : ℤ, D.piece (p, p)) ↔
        e ((1 : ℂ) ⊗ₜ[ℚ] x) ∈ ⨆ p : ℤ, piece p p := by
    intro x
    rw [← Submodule.map_iSup]
    constructor
    · intro h
      exact ⟨_, h, rfl⟩
    · rintro ⟨u, hu, huv⟩
      have hux : u = (1 : ℂ) ⊗ₜ[ℚ] x := e.injective huv
      exact hux ▸ hu
  have h1 : ∀ x : H, x ∈ ratFix ↔ e ((1 : ℂ) ⊗ₜ[ℚ] x) ∈ ⨆ p : ℤ, piece p p := by
    intro x
    constructor
    · intro hx
      exact (hmemDiag x).1 (hodgeGroupRationalFixed_mem_diagonal H D x hx)
    · intro hx
      have hxdiag : (1 : ℂ) ⊗ₜ[ℚ] x ∈ ⨆ p : ℤ, D.piece (p, p) := (hmemDiag x).2 hx
      exact (hodgeGroupDiagonalSpan_le_fixedSubspace H D)
        (Submodule.subset_span ⟨⟨x, hxdiag⟩, rfl⟩)
  have hAeq : A = Submodule.span ℂ (Set.range fun x :
      {x : H // e ((1 : ℂ) ⊗ₜ[ℚ] x) ∈ ⨆ p : ℤ, piece p p} => e ((1 : ℂ) ⊗ₜ[ℚ] (x : H))) := rfl
  have hA : Fix.map e.toLinearMap = A := by
    have hFix : Fix = Offline.hodgeGroupComplexFixedSubspace H D := rfl
    rw [hFix, hAeq, hodgeGroupComplexFixedSubspace_eq_span, Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨⟨x, (hmemDiag x).1 x.2⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨⟨x, (hmemDiag x).2 x.2⟩, rfl⟩, rfl⟩
  have h2 : ∀ x : H, x ∈ ratFix ↔ e ((1 : ℂ) ⊗ₜ[ℚ] x) ∈ A := by
    intro x
    rw [← hA, hmemFix]
    rfl
  refine ⟨h1, h2, ?_, hA⟩
  apply Submodule.map_injective_of_injective e.injective
  rw [hA, hAeq, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨y, hy⟩, rfl⟩
    exact ⟨(1 : ℂ) ⊗ₜ[ℚ] y, ⟨y, (h1 y).2 hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨⟨y, (h1 y).1 hy⟩, rfl⟩

end HodgeAtoms
