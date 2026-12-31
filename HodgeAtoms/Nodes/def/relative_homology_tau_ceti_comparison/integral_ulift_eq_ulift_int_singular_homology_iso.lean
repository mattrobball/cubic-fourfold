module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

public section

open CategoryTheory

namespace HodgeAtoms

/-- The isomorphism `relativeHomologyULiftIntegralIso`, from Tau Ceti relative singular
homology with coefficients `ULift ℤ` to HodgeConjecture's integral relative homology, is
Tau Ceti's own `TopPair.uliftIntSingularHomologyIso` (which lands in Tau Ceti relative
homology with coefficients `ℤ`) followed by the inverse of the HodgeConjecture-to-Tau-Ceti
comparison `relativeHomologyTauCetiIso`. -/
@[blueprint "integral_ulift_eq_ulift_int_singular_homology_iso"]
theorem relativeHomologyULiftIntegralIso_eq_uliftIntSingularHomologyIso (P : TopPair.{0}) (n : ℕ) :
    relativeHomologyULiftIntegralIso P n =
      TopPair.uliftIntSingularHomologyIso P n ≪≫
        (relativeHomologyTauCetiIso ℤ P n).symm := by
  let eIso : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ :=
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso
  have hhom : TauCeti.uliftIntIso.hom = eIso.hom := by
    ext x
    exact TauCeti.uliftIntIso_hom_apply x
  have hcoeff : (relativeHomologyULiftIntegralIso P n).hom =
        HomologicalComplex.homologyMap
            (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.hom).app
              (TopPair.toSSetPair.obj P)) n ≫
          (relativeHomologyTauCetiIso ℤ P n).inv := by
    unfold relativeHomologyULiftIntegralIso
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      HomologicalComplex.homologyFunctor_map]
    congr 1
    apply congrArg (HomologicalComplex.homologyMap · n)
    simp [eIso]
  have hlib : (TopPair.uliftIntSingularHomologyIso P n).hom =
        HomologicalComplex.homologyMap
            (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.hom).app
              (TopPair.toSSetPair.obj P)) n := by
    rw [TopPair.uliftIntSingularHomologyIso_hom, hhom,
      TopPair.singularHomologyCoefficientMap_def]
  apply Iso.ext
  rw [hcoeff, Iso.trans_hom, hlib, Iso.symm_hom]

end HodgeAtoms
