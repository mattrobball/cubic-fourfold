module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.stage_fibre
public import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.divisor_derivative.api
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward

namespace HodgeAtoms

/-- Evaluation of the stage divisor on a curve pushed along the marked fibre. -/
theorem borelStage_numericalCharacter
    (Y Z : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    {s : ℕ} (hs : 2 < s) (p : Y.over ⟶ Z.over) [IsProper p.left]
    (e : TopCat.of (ComplexPoint Z.over) ⟶ TopCat.of (borelApproximation (ComplexPoint Y.over) s))
    (he : complexAnalytification.map p ≫ e = borelFibreInclusion (ComplexPoint Y.over) s)
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2)
    (d : effectiveNumericalCurveClasses Y.structureMap) :
    letI : IsLocallyNoetherian Z.over.left := inferInstanceAs (IsLocallyNoetherian Z.scheme)
    letI : LocallyOfFiniteType (Z.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Z.structureMap)
    letI : SecondCountableTopology (ComplexPoint Z.over) := ComplexPoint.secondCountableTopology Z.over
    (numericalPairing Z.over (TopologicalSpace.dim Z.over.left)).2.choose
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        e 2).hom (borelStageComponent (ComplexPoint Y.over) s 2 ξ))
      (properNumericalCurvePushforward p.left (Over.w p) d.1) = equivariantDegreeTwoCharacter Y ξ d := by
  letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
  letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  letI : SecondCountableTopology (ComplexPoint Y.over) := ComplexPoint.secondCountableTopology Y.over
  letI : IsLocallyNoetherian Z.over.left := inferInstanceAs (IsLocallyNoetherian Z.scheme)
  letI : LocallyOfFiniteType (Z.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Z.structureMap)
  letI : SecondCountableTopology (ComplexPoint Z.over) := ComplexPoint.secondCountableTopology Z.over
  dsimp only
  rw [numericalPairing_pushforward Y.over Z.over (TopologicalSpace.dim Y.over.left)
    (TopologicalSpace.dim Z.over.left) p, equivariantDegreeTwoCharacter_apply]
  have h := TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) (complexAnalytification.map p) e 2
    (borelStageComponent (ComplexPoint Y.over) s 2 ξ)
  rw [he] at h
  exact congrArg (fun a => (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2.choose a d.1)
    (h.symm.trans (borelStageComponent_fibre _ hs ξ))

end HodgeAtoms
