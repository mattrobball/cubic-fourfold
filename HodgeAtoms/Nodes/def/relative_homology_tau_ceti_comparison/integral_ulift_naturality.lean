module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.naturality
import TauCeti.AlgebraicTopology.Singular.Relative

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Relative homology with `ULift ℤ` coefficients, read in integral relative homology, is
natural in maps of pairs. -/
@[blueprint "def.relative_homology_tau_ceti_comparison.integral_ulift_naturality"]
theorem relativeHomologyULiftIntegralIso_naturality
    {Q Q' : TopPair.{0}} {n : ℕ} (f : Q ⟶ Q')
    (u : (Q.singularHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) n : ModuleCat.{0} ℤ)) :
    (relativeHomologyULiftIntegralIso Q' n).hom
        ((TopPair.singularHomologyMap f (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom u) =
      relativeHomologyMap ℤ n f ((relativeHomologyULiftIntegralIso Q n).hom u) := by
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let B : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let eIso : Z ≅ B := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
  have hcoeff : ∀ (R0 : TopPair.{0}),
      (relativeHomologyULiftIntegralIso R0 n).hom =
        HomologicalComplex.homologyMap
            (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.hom).app
              (TopPair.toSSetPair.obj R0)) n ≫
          (relativeHomologyTauCetiIso ℤ R0 n).inv := by
    intro R0
    unfold relativeHomologyULiftIntegralIso
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      HomologicalComplex.homologyFunctor_map]
    congr 1
    apply congrArg (HomologicalComplex.homologyMap · n)
    simp [eIso]
  have h1 : HomologicalComplex.homologyMap
        (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.hom).app
          (TopPair.toSSetPair.obj Q)) n ≫
      TopPair.singularHomologyMap f B n =
    TopPair.singularHomologyMap f Z n ≫
      HomologicalComplex.homologyMap
        (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.hom).app
          (TopPair.toSSetPair.obj Q')) n := by
    rw [← TopPair.singularHomologyCoefficientMap_def eIso.hom Q n,
      ← TopPair.singularHomologyCoefficientMap_def eIso.hom Q' n]
    exact (TopPair.singularHomologyMap_singularHomologyCoefficientMap eIso.hom f n).symm
  have h2 : (relativeHomologyFunctor ℤ n).map f ≫ (relativeHomologyTauCetiIso ℤ Q' n).hom =
      (relativeHomologyTauCetiIso ℤ Q n).hom ≫ TopPair.singularHomologyMap f B n :=
    relativeHomologyTauCetiIso_naturality ℤ f n
  have h3 : TopPair.singularHomologyMap f B n ≫ (relativeHomologyTauCetiIso ℤ Q' n).inv =
      (relativeHomologyTauCetiIso ℤ Q n).inv ≫ (relativeHomologyFunctor ℤ n).map f := by
    rw [← cancel_mono (relativeHomologyTauCetiIso ℤ Q' n).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, h2, Iso.inv_hom_id_assoc]
  have hsq : TopPair.singularHomologyMap f Z n ≫ (relativeHomologyULiftIntegralIso Q' n).hom =
      (relativeHomologyULiftIntegralIso Q n).hom ≫ (relativeHomologyFunctor ℤ n).map f := by
    rw [hcoeff Q', hcoeff Q, ← Category.assoc, ← h1, Category.assoc, h3, Category.assoc]
  exact ConcreteCategory.congr_hom hsq u

end HodgeAtoms
