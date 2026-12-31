module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.unit_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api
import HodgeAtoms.Blueprint.Attr

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory _root_.AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

/-- Transporting the lifted degree-zero unit class to complex singular cohomology gives the
complex degree-zero unit class. -/
theorem complexPointULiftToBetti_unit
    (Y : SmoothProjectiveComplexVariety) :
    let T : TopCat := TopCat.of (ComplexPoint Y.over)
    complexPointULiftToBetti Y.over
      (DirectSum.of _ 0
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
          (singularCochainULiftIso ℂ T).1).inv.hom
            (TopCat.singularCohomologyZeroOne (k := ℂ) T)))
      = DirectSum.of (fun n => Singular.Cohomology ℂ T n) 0
        (Singular.cohomologyUnitZero ℂ T) := by
  intro T
  let e : (T.singularCohomology (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) 0) ≃ₗ[ℂ]
      (T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0) :=
    ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
      (singularCochainULiftIso ℂ T).1).toLinearEquiv
  let t : T.singularCohomology (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) 0 :=
    e.symm (TopCat.singularCohomologyZeroOne (k := ℂ) T)
  have ht : t = (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
      (singularCochainULiftIso ℂ T).1).inv.hom
        (TopCat.singularCohomologyZeroOne (k := ℂ) T)) := rfl
  rw [← ht, complexPointULiftToBetti_of Y.over t]
  have hcomp := actualComplexPointSingularCohomologyULiftIso_eq_mapIso Y.over ℂ 0
  have hdeg : ((actualComplexPointSingularCohomologyULiftIso Y.over ℂ 0).toLinearEquiv) t =
      TopCat.singularCohomologyZeroOne (k := ℂ) T := by
    rw [hcomp]
    change e t = TopCat.singularCohomologyZeroOne (k := ℂ) T
    exact e.apply_symm_apply (TopCat.singularCohomologyZeroOne (k := ℂ) T)
  change DirectSum.of (fun n => Singular.Cohomology ℂ T n) 0
    (complexBettiCompare T 0
      (((actualComplexPointSingularCohomologyULiftIso Y.over ℂ 0).toLinearEquiv) t)) = _
  rw [hdeg, complexBettiCompare.eq_def,
    cochainModelComparison_symm_singularCohomologyZeroOne]

end HodgeAtoms
