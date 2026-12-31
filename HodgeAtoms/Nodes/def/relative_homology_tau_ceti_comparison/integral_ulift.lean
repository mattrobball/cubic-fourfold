module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison

/-!
# Integral relative homology: Tau Ceti's `ULift ℤ` coefficients versus HodgeConjecture

Tau Ceti's integral local homology, local orientations and fundamental classes use the
coefficient object `ModuleCat.of ℤ (ULift.{0} ℤ)`.  The `ℤ`-linear isomorphism `ULift ℤ ≃ ℤ`
induces, through the functoriality of Tau Ceti's relative singular chains in the coefficient
object, an isomorphism with coefficients `ModuleCat.of ℤ ℤ`; composed with the inverse of
`HodgeAtoms.relativeHomologyTauCetiIso` it lands in HodgeConjecture's `RelativeHomology ℤ`.
-/

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

/-- For a topological pair `(X, A)` (universe `0`) and `n ≥ 0`, the isomorphism from Tau Ceti's
relative singular homology with coefficients `ULift ℤ` to HodgeConjecture's `H_n(X, A; ℤ)`:
change of coefficients along `ULift ℤ ≃ ℤ` on Tau Ceti's relative chains, followed by the
inverse of the comparison `relativeHomologyTauCetiIso`. -/
@[blueprint "def.relative_homology_tau_ceti_comparison.integral_ulift"]
noncomputable def relativeHomologyULiftIntegralIso (P : TopPair.{0}) (n : ℕ) :
    P.singularHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) n ≅
      AlgebraicTopology.Singular.RelativeHomology ℤ P n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (eqToIso (TopPair.singularChainComplexFunctor_obj_obj P _).symm ≪≫
        ((TopPair.singularChainComplexFunctor (ModuleCat.{0} ℤ)).mapIso
          (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app P ≪≫
        eqToIso (TopPair.singularChainComplexFunctor_obj_obj P _)) ≪≫
    (relativeHomologyTauCetiIso ℤ P n).symm

end HodgeAtoms
