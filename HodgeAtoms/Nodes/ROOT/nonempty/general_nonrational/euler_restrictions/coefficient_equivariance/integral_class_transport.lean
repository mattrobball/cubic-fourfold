module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.tangent_chern_coeff_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import StacksFrontier.RingTheory.Cech.Tensor

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- The Euler Betti comparison followed by the complex comparison to Tau Ceti
cohomology sends the complexified rationalization of an integral degree-two
class, placed in degree two, to the complex integral class in degree two. -/
theorem eulerBettiComparison_integral_class_transport
    (Y : SmoothProjectiveComplexVariety)
    (a : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint Y.over)) 2) :
    let T : TopCat := TopCat.of (ComplexPoint Y.over)
    ((eulerBettiComparison Y).trans (complexBettiToTauCeti T))
        ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.lof ℚ ℕ
          (fun k => AlgebraicTopology.Singular.Cohomology ℚ T k) 2
          (integralToRationalCohomology T 2 a)) =
      DirectSum.lof ℂ ℕ
        (fun k => ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2
        (complexIntegralClass T 2 a) := by
  intro T
  dsimp only [T]
  letI : Smooth Y.over.hom := Y.smooth
  letI : IsProjective Y.over.hom := Y.projective
  letI : AlgebraicGeometry.IsIntegral Y.over.left := Y.isIntegral
  have ht : complexIntegralClass T 2 a =
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ T).1 2).hom
        ((complexCoefficients (ComplexPoint Y.over) 2).1.1
          ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 2).toLinearEquiv.symm
            ((cochainModelComparison ℚ T 2).hom (integralToRationalCohomology T 2 a)))) :=
    tangent_chern_coeff_transport Y a
  have hq : ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso
        (bettiHcCochainIso ℚ T).symm).toLinearEquiv (integralToRationalCohomology T 2 a) =
      (cochainModelComparison ℚ T 2).hom (integralToRationalCohomology T 2 a) := by
    rw [cochainModelComparison_eq_homologyMapIso]
    rfl
  have hcomp : (actualComplexPointSingularCohomologyULiftIso Y.over ℂ 2).toLinearEquiv
        ((complexCoefficients (ComplexPoint Y.over) 2).1.1
          ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 2).toLinearEquiv.symm
            (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso
              (bettiHcCochainIso ℚ T).symm).toLinearEquiv
                (integralToRationalCohomology T 2 a)))) =
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ T).1 2).hom
        ((complexCoefficients (ComplexPoint Y.over) 2).1.1
          ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 2).toLinearEquiv.symm
            ((cochainModelComparison ℚ T 2).hom (integralToRationalCohomology T 2 a)))) := by
    rw [hq, actualComplexPointSingularCohomologyULiftIso_eq_mapIso]
    rfl
  rw [ht]
  simp only [LinearEquiv.trans_apply, eulerBettiComparison.eq_def,
    complexBettiToTauCeti.eq_def, complexPointULiftToBetti.eq_def,
    LinearEquiv.baseChange_tmul]
  rw [(smoothProjectiveTotalBettiCoefficientComparison Y.over).2 1 _]
  simp only [one_smul, DirectSum.coe_congrLinearEquiv]
  letI : ∀ n, Module ℚ (↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of (ComplexPoint Y.over))))) :=
    fun n => Module.compHom _ (algebraMap ℚ ℂ)
  erw [DirectSum.lmap_lof, DirectSum.lmap_lof, DirectSum.lmap_lof, DirectSum.lmap_lof]
  erw [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  exact congrArg (DirectSum.lof ℂ ℕ
    (fun k => ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2) hcomp

end HodgeAtoms
