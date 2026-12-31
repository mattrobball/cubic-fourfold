module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.chosen_witness_transport_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.complexified_tangent_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings.actual_tangent_first_chern_class_tc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.tangent_chern_integral_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.tangent_chern_coeff_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiCompare
public import TauCeti.Topology.Algebra.Module.FiniteDimension

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory

namespace HodgeAtoms

/-- The two constructions of `c₁(T_Y) ∈ H²(Y(ℂ);ℂ)` agree: the class obtained from the first Chern
class of the determinant of the dual cotangent sheaf, read through the lifted-coefficient and
Betti comparisons, is the complexification of the rational tangent first Chern class. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.tangent_chern_class_comparison"]
theorem tangentChernClass_comparison (Y : SmoothProjectiveComplexVariety) :
    let T : TopCat := TopCat.of (ComplexPoint Y.over)
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    ((actualComplexPointSingularCohomologyULiftIso Y.over ℂ 2).toLinearEquiv.trans
        (complexBettiCompare T 2))
        (actualTangentFirstChernClassTC Y N) =
      complexifiedTangentChernClass Y := by
  have hIntegral := HodgeAtoms.tangent_chern_integral_exists Y
  have hCoeff := HodgeAtoms.tangent_chern_coeff_transport Y
    ((HodgeAtoms.tangentFirstChernClass Y.over
      (TopologicalSpace.dim Y.over.left)).1)
  dsimp only
  calc ((actualComplexPointSingularCohomologyULiftIso Y.over ℂ 2).toLinearEquiv.trans
        (complexBettiCompare (TopCat.of (ComplexPoint Y.over)) 2))
        (actualTangentFirstChernClassTC Y (TopologicalSpace.dim Y.over.left))
      = ((actualComplexPointSingularCohomologyULiftIso Y.over ℂ 2).toLinearEquiv.trans
        (complexBettiCompare (TopCat.of (ComplexPoint Y.over)) 2))
        ((HomologicalComplex.homologyMapIso
          (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Y.over))).1 2).inv
        (complexIntegralClass (TopCat.of (ComplexPoint Y.over)) 2
          ((tangentFirstChernClass Y.over (TopologicalSpace.dim Y.over.left)).1))) := by
        rw [hIntegral]
    _ = complexifiedTangentChernClass Y := by
        have hQ := LinearEquiv.ext
          (chosenWitnessTransportEq (TopCat.of (ComplexPoint Y.over)) 2)
        rw [complexBettiCompare_eq_choose, complexifiedTangentChernClass.eq_def, hCoeff]
        dsimp only
        rw [hQ]
        have hId : ∀ x : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift ℂ)) ℂ (ModuleCat.of ℂ (ULift ℂ)) 2).obj (Opposite.op (TopCat.of (ComplexPoint Y.over))),
          (HomologicalComplex.homologyMapIso
            (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Y.over))).1 2).inv
              ((HomologicalComplex.homologyMapIso
                (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Y.over))).1 2).hom x) = x :=
          fun x => (HomologicalComplex.homologyMapIso
            (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Y.over))).1 2).toLinearEquiv.left_inv x
        rw [hId, tangentFirstChernClass.eq_def] <;> exact Eq.refl _

end HodgeAtoms
