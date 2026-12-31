module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.piece_comparison.betti_derham_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.piece_comparison.geometric_hodge_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Topology.Instances.ENat

@[expose] public section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ComplexPoint
open scoped ContDiff DirectSum Manifold TensorProduct

/-- Outside the first quadrant, the `(p, q)` piece of the canonical rational Hodge
structure of a smooth projective complex variety is zero. -/
private theorem hodgeWeightSpaces_pieces_vanish (Y : SmoothProjectiveComplexVariety) :
    let T := TopCat.of Y.analyticPoint
    let H : Type := ⨁ k : ℕ, (AlgebraicTopology.Singular.Cohomology ℚ T k : Type)
    let HC : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
    letI : FiniteDimensional ℚ H :=
      (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
    let D := TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over
    let liftRational := DirectSum.congrLinearEquiv fun k : ℕ =>
      (cochainModelComparison ℚ T k).toLinearEquiv.trans
        (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv
    let e : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ HC :=
      (liftRational.baseChange ℚ ℂ _ _).trans
        (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
    let d := TopologicalSpace.dim Y.scheme
    letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
    let piece : ℕ → ℕ → Submodule ℂ (DirectSum ℕ HC) := fun p q =>
      (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint p q).map
        (DirectSum.lof ℂ ℕ HC (p + q))
    ∀ p q : ℤ, ¬(0 ≤ p ∧ 0 ≤ q) → (D.piece (p, q)).map e.toLinearMap = ⊥ := by
  intro T H HC D liftRational e d piece
  intro p q h
  have hcan :
      D.piece (p, q) = (canonicalRationalHodgeStructure Y.over).piece (p, q) := by
    have hc := (TwistInvariance.componentwiseBettiHodgeFacts Y.over).2.2.2.2 (p, q)
    exact hc
  have hbot : D.piece (p, q) = ⊥ := by
    rw [hcan]
    simp [canonicalRationalHodgeStructure, h]
  rw [hbot, Submodule.map_bot]

/-- Inside the first quadrant, the `(p, q)` piece of the canonical rational Hodge
structure of a smooth projective complex variety maps under the total Betti coefficient
comparison to the geometric Hodge component `H^{p,q}(Y)`. -/
private theorem hodgeWeightSpaces_pieces_bridge (Y : SmoothProjectiveComplexVariety) :
    let T := TopCat.of Y.analyticPoint
    let H : Type := ⨁ k : ℕ, (AlgebraicTopology.Singular.Cohomology ℚ T k : Type)
    let HC : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
    letI : FiniteDimensional ℚ H :=
      (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
    let D := TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over
    let liftRational := DirectSum.congrLinearEquiv fun k : ℕ =>
      (cochainModelComparison ℚ T k).toLinearEquiv.trans
        (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv
    let e : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ HC :=
      (liftRational.baseChange ℚ ℂ _ _).trans
        (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
    let d := TopologicalSpace.dim Y.scheme
    letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
    let piece : ℕ → ℕ → Submodule ℂ (DirectSum ℕ HC) := fun p q =>
      (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint p q).map
        (DirectSum.lof ℂ ℕ HC (p + q))
    ∀ p q : ℤ, 0 ≤ p → 0 ≤ q →
      (D.piece (p, q)).map e.toLinearMap = piece p.toNat q.toNat := by
  intro T H HC D liftRational e d piece
  intro p q hp hq
  have hcan : D.piece (p, q) = (canonicalRationalHodgeStructure Y.over).piece (p, q) := by
    have hc := (TwistInvariance.componentwiseBettiHodgeFacts Y.over).2.2.2.2 (p, q)
    exact hc
  let beta := DirectSum.congrLinearEquiv fun k : ℕ =>
    (actualComplexPointSingularCohomologyULiftIso Y.over ℂ k).toLinearEquiv.trans
      (singularToDeRhamComparison Y.over k)
  have hcompat : beta.toLinearMap.comp e.toLinearMap =
      TwistInvariance.totalBettiToDeRham Y.over := by
    simpa [beta, e, liftRational, T, HC, H] using HodgeAtoms.hodgeWeightSpaces_bettiDeRhamCompatibility Y
  have hgeom := HodgeAtoms.hodgeWeightSpaces_geometricHodgeComponent Y p q hp hq
  rw [hcan, canonicalRationalHodgeStructure]
  simp only [if_pos (show 0 ≤ p ∧ 0 ≤ q from ⟨hp, hq⟩)]
  let drPiece : Submodule ℂ (DirectSum ℕ
      (fun k : ℕ => DeRhamHypercohomology Y.over (k : ℤ))) :=
    (hodgePiece Y.over p q ((p + q).toNat : ℤ)).map
      (DirectSum.lof ℂ ℕ (fun k : ℕ => DeRhamHypercohomology Y.over (k : ℤ))
        (p + q).toNat)
  change (Submodule.comap (TwistInvariance.totalBettiToDeRham Y.over) drPiece).map
      e.toLinearMap = piece p.toNat q.toNat
  calc
    (Submodule.comap (TwistInvariance.totalBettiToDeRham Y.over) drPiece).map e.toLinearMap =
        drPiece.map beta.symm.toLinearMap := by
      rw [← hcompat]
      ext x
      simp only [Submodule.mem_map, Submodule.mem_comap, LinearMap.comp_apply,
        LinearEquiv.coe_coe]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨beta (e y), hy, by simp⟩
      · rintro ⟨z, hz, hx⟩
        refine ⟨e.symm (beta.symm z), ?_, ?_⟩
        · simpa using hz
        · simpa [hx]
    _ = piece p.toNat q.toNat := by
      simpa [drPiece, beta, piece] using hgeom

/-- Under the total Betti coefficient comparison, the `(p, q)` piece of the canonical rational
Hodge structure of `Y` is the geometric Hodge component `H^{p,q}(Y)` in degree `p + q` when
`p, q ≥ 0`, and is zero otherwise. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.piece_comparison"]
theorem hodgeWeightSpaces_pieces (Y : SmoothProjectiveComplexVariety) :
    let T := TopCat.of Y.analyticPoint
    let H : Type := ⨁ k : ℕ, (AlgebraicTopology.Singular.Cohomology ℚ T k : Type)
    let HC : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
    letI : FiniteDimensional ℚ H :=
      (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
    let D := TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over
    let liftRational := DirectSum.congrLinearEquiv fun k : ℕ =>
      (cochainModelComparison ℚ T k).toLinearEquiv.trans
        (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv
    let e : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ HC :=
      (liftRational.baseChange ℚ ℂ _ _).trans
        (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
    let d := TopologicalSpace.dim Y.scheme
    letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
    let piece : ℕ → ℕ → Submodule ℂ (DirectSum ℕ HC) := fun p q =>
      (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint p q).map
        (DirectSum.lof ℂ ℕ HC (p + q))
    ∀ p q : ℤ, (D.piece (p, q)).map e.toLinearMap =
      if 0 ≤ p ∧ 0 ≤ q then piece p.toNat q.toNat else ⊥ := by
  intro T H HC D liftRational e d piece
  intro p q
  by_cases h : 0 ≤ p ∧ 0 ≤ q
  · rw [ite_eq_left h]
    exact hodgeWeightSpaces_pieces_bridge Y p q h.1 h.2
  · rw [ite_eq_right h]
    exact hodgeWeightSpaces_pieces_vanish Y p q h

end HodgeAtoms
