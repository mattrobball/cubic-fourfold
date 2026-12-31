module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped AlgebraicGeometry

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- The numerical character of a degree-two Borel class whose Kronecker evaluation kills the
equivariant divisor pairing kernel is the quotient lift of that evaluation on complex images
of integral Borel curve classes. -/
@[blueprint "master_numerical_character"]
noncomputable def masterNumericalCharacter
    (W : Over Base) [MulAction ℂˣ (ComplexPoint W)] [ContinuousSMul ℂˣ (ComplexPoint W)]
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2)
    (hξ : equivariantDivisorPairingKernel (ComplexPoint W) (borelGeneratedCurveSubgroup W) ≤
      (((TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximation (ComplexPoint W) 2) ℂ 2 ξ).hom.toAddMonoidHom).comp
          ((integralToComplexHomology (borelApproximation (ComplexPoint W) 2) 2).comp
            (borelGeneratedCurveSubgroup W).subtype)).ker) :
    EquivariantNumericalCurveGroup W →+ ℂ :=
  QuotientAddGroup.lift _ _ hξ

end HodgeAtoms
