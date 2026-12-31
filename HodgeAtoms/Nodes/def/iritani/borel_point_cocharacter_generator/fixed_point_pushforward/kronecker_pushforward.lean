module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.equivariantDivisorPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import Mathlib.Topology.VectorBundle.Constructions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology.api

public noncomputable section

open CategoryTheory AlgebraicTopology Bundle

namespace HodgeAtoms

/-- Kronecker pairing with complex coefficients is natural for complexified integral classes:
pairing the pull-back of `c` with the complexification of `σ` equals pairing `c` with the
complexification of the push-forward of `σ`. -/
@[blueprint "HodgeAtoms.singularKronecker_integralToComplexHomology_naturality"]
theorem singularKronecker_integralToComplexHomology_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    (c : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
      (Opposite.op Y))
    (σ : ↑(Singular.Homology ℤ X 2)) :
    (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) X ℂ 2
        (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).map
          f.op).hom c)).hom
        (integralToComplexHomology X 2 σ) =
      (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) Y ℂ 2 c).hom
        (integralToComplexHomology Y 2
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map f).hom σ)) := by
  rw [integralToComplexHomology_naturality]
  have h := TopCat.singularKronecker_naturality (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
    f ℂ 2 c
  exact congrArg (fun φ => φ.hom (integralToComplexHomology X 2 σ)) h

end HodgeAtoms
