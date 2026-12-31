module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_character
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_character

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped AlgebraicGeometry

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- Evaluation of the master numerical character on a quotient class: it is the Kronecker
pairing of the class with the complexification of a representing integral Borel curve class. -/
theorem masterNumericalCharacter_mk (W : Over Base)
    [MulAction ℂˣ (ComplexPoint W)] [ContinuousSMul ℂˣ (ComplexPoint W)]
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2)
    (hξ : equivariantDivisorPairingKernel (ComplexPoint W) (borelGeneratedCurveSubgroup W) ≤
      (((TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximation (ComplexPoint W) 2) ℂ 2 ξ).hom.toAddMonoidHom).comp
          ((integralToComplexHomology (borelApproximation (ComplexPoint W) 2) 2).comp
            (borelGeneratedCurveSubgroup W).subtype)).ker)
    (γ : borelGeneratedCurveSubgroup W) :
    masterNumericalCharacter W ξ hξ (QuotientAddGroup.mk γ) =
      (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximation (ComplexPoint W) 2) ℂ 2 ξ).hom
        (integralToComplexHomology (borelApproximation (ComplexPoint W) 2) 2 γ.1) := by
  simp only [masterNumericalCharacter, QuotientAddGroup.lift_mk]
  rfl

end HodgeAtoms
