module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.euler_betti_naturality

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open Stack in
/-- A complex class on a space, carried to a model of the space and back through the rational
cohomology of the model, does not depend on the model. -/
theorem baseChange_pullback_model_eq (C C' : SmoothProjectiveComplexVariety)
    (Y : Over (Spec (CommRingCat.of ℂ))) (e : C.over ≅ Y) (e' : C'.over ≅ Y)
    (y : OrdinaryCohomologyRing (ComplexPoint Y) ℂ) :
    (DirectSum.lmap fun k => Singular.cohomologyMap ℚ k
      (TopCat.ofHom (Point.continuousMap e.inv) :
        TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint C.over))).baseChange ℂ
      ((eulerBettiComparison C).symm ((complexBettiToTauCeti (TopCat.of (ComplexPoint C.over))).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap e.hom) y))) =
    (DirectSum.lmap fun k => Singular.cohomologyMap ℚ k
      (TopCat.ofHom (Point.continuousMap e'.inv) :
        TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint C'.over))).baseChange ℂ
      ((eulerBettiComparison C').symm ((complexBettiToTauCeti (TopCat.of (ComplexPoint C'.over))).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap e'.hom) y))) := by
  let f : TopCat.of (ComplexPoint C.over) ⟶ TopCat.of (ComplexPoint Y) :=
    TopCat.ofHom (Point.continuousMap e.hom)
  let f' : TopCat.of (ComplexPoint C'.over) ⟶ TopCat.of (ComplexPoint Y) :=
    TopCat.ofHom (Point.continuousMap e'.hom)
  let h : TopCat.of (ComplexPoint C.over) ⟶ TopCat.of (ComplexPoint C'.over) :=
    TopCat.ofHom (Point.continuousMap (e.hom ≫ e'.inv))
  let i : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint C.over) :=
    TopCat.ofHom (Point.continuousMap e.inv)
  let i' : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint C'.over) :=
    TopCat.ofHom (Point.continuousMap e'.inv)
  have hf : h ≫ f' = f := by
    refine TopCat.hom_ext (ContinuousMap.ext fun p => ?_)
    change (p ≫ e.hom ≫ e'.inv) ≫ e'.hom = p ≫ e.hom
    simp
  have hi : i ≫ h = i' := by
    refine TopCat.hom_ext (ContinuousMap.ext fun p => ?_)
    change (p ≫ e.inv) ≫ e.hom ≫ e'.inv = p ≫ e'.inv
    simp
  set x' := (eulerBettiComparison C').symm
    ((complexBettiToTauCeti (TopCat.of (ComplexPoint C'.over))).symm
      (ordinaryCohomologyPullback ℂ (Point.continuousMap e'.hom) y)) with hx'
  have hx : (eulerBettiComparison C).symm
      ((complexBettiToTauCeti (TopCat.of (ComplexPoint C.over))).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap e.hom) y)) =
      (DirectSum.lmap fun k => Singular.cohomologyMap ℚ k h).baseChange ℂ x' := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_eq,
      complexBettiToTauCeti_eulerBettiComparison_baseChange_naturality, hx',
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    refine DFinsupp.ext fun k => ?_
    change (ordinaryCohomologyPullback ℂ f.hom y) k =
      TopCat.singularCohomologyMap h k ((ordinaryCohomologyPullback ℂ f'.hom y) k)
    rw [ordinaryCohomologyPullback_apply, ordinaryCohomologyPullback_apply, ← hf,
      TopCat.singularCohomologyMap_comp]
    rfl
  rw [hx, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  congr 2
  refine LinearMap.ext fun v => DFinsupp.ext fun k => ?_
  change Singular.cohomologyMap ℚ k i (Singular.cohomologyMap ℚ k h (v k)) =
    Singular.cohomologyMap ℚ k i' (v k)
  rw [← hi, Singular.cohomologyMap_comp]
  rfl

end HodgeAtoms
