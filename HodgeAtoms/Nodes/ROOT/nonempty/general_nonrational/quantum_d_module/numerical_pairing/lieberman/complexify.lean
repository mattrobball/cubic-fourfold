module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

/-- Change of coefficients `ℚ → ℂ` on singular cohomology of degree `n`, through the `ULift`
coefficient comparison: the same composite that sends a rational first Chern class to its complex
image in `numerical_pairing`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify"]
noncomputable def rationalToComplexCohomology (T : TopCat.{0}) (n : ℕ) :
    T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n →+
      T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n :=
  (HomologicalComplex.homologyMap (singularCochainULiftIso ℂ T).1.hom n).hom.toAddMonoidHom.comp
    ((((rationalToComplexBettiCoefficients T).1.2.1 n).hom.toAddMonoidHom).comp
      (HomologicalComplex.homologyMap (singularCochainULiftIso ℚ T).1.inv n).hom.toAddMonoidHom)

end HodgeAtoms
