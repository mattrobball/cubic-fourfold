module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import Other.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.change_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.rational_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm

public noncomputable section

open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms

/-- Extend the rational identity by linearity in all three arguments. -/
theorem bilinear_commute_extends (Y X : SmoothProjectiveComplexVariety) (f : Y.over ⟶ X.over) :
    let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
    let Hq := OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ
    let change : Hq → H :=
      DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
    ∀ (Φ : H →ₗ[ℂ] Module.Dual ℂ H),
      (∀ (u : (TopCat.of (ComplexPoint X.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2) (x y : Hq),
        let p := ordinaryCohomologyPullback ℚ (Point.continuousMap f) (DirectSum.of _ 2 u)
        Φ (change (p * x)) (change y) = Φ (change x) (change (p * y))) →
      ∀ (ξ : (TopCat.of (ComplexPoint X.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (x y : H),
        let c := ordinaryCohomologyPullback ℂ (Point.continuousMap f) (DirectSum.of _ 2 ξ)
        Φ (c * x) y = Φ x (c * y) := by
  intro H Hq change Φ h ξ x y
  let T := TopCat.of (ComplexPoint X.over)
  let C := (ordinaryCohomologyPullback ℂ (Point.continuousMap f)).toLinearMap.comp
    (DirectSum.lof ℂ ℕ (fun i => ↥(T.singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i)) 2)
  let L := ((Φ.comp (LinearMap.mulRight ℂ x)).flip y).comp C
  let R := (Φ x).comp ((LinearMap.mulRight ℂ y).comp C)
  suffices L = R from LinearMap.congr_fun this ξ
  apply LinearMap.ext_on (smoothProjective_rationalToComplex_span_eq_top X 2)
  rintro _ ⟨u, rfl⟩
  let p := ordinaryCohomologyPullback ℚ (Point.continuousMap f) (DirectSum.of _ 2 u)
  have hc : C (rationalToComplexCohomology T 2 u) = change p := by
    have hch := ordinaryCohomologyPullback_change (complexAnalytification.map f)
      (DirectSum.of _ 2 u)
    exact (congrArg (ordinaryCohomologyPullback ℂ (Point.continuousMap f))
      (DirectSum.map_of (rationalToComplexCohomology T) 2 u)).symm.trans hch
  change Φ (C (rationalToComplexCohomology T 2 u) * x) y =
    Φ x (C (rationalToComplexCohomology T 2 u) * y)
  rw [hc]
  have span : Submodule.span ℂ (Set.range change) = ⊤ :=
    ordinaryCohomologyRing_change_span_eq_top Y
  let M : H →ₗ[ℂ] H := LinearMap.mulLeft ℂ (change p)
  suffices Φ.comp M = (Φ.flip.comp M).flip from
    LinearMap.congr_fun (LinearMap.congr_fun this x) y
  apply LinearMap.ext_on span
  rintro _ ⟨v, rfl⟩
  apply LinearMap.ext_on span
  rintro _ ⟨w, rfl⟩
  have hv : change (p * v) = change p * change v :=
    rationalToComplexMap_mul (ComplexPoint Y.over) p v
  have hw : change (p * w) = change p * change w :=
    rationalToComplexMap_mul (ComplexPoint Y.over) p w
  change Φ (change p * change v) (change w) = Φ (change v) (change p * change w)
  rw [← hv, ← hw]
  exact h u v w

end HodgeAtoms
