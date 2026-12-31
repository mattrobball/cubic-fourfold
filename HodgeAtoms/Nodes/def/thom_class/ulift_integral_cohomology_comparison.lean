module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.ulift_comparison
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralCohomologyULift
import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.ulift_comparison.api
import TauCeti.CategoryTheory.Linear.Int

public section

open CategoryTheory TauCeti

namespace HodgeAtoms

attribute [-instance] CategoryTheory.Linear.preadditiveIntLinear

local notation "Zm" => (ModuleCat.of ℤ ℤ)
local notation "Um" => (ModuleCat.of ℤ (ULift ℤ))

/-- The two library maps taking lifted integral cohomology to ordinary integer coefficients
give the homology map of the project's cochain comparison. -/
theorem uliftIntegralCohomologyIso_eq_cochainULiftIso (X : TopCat.{0}) (n : ℕ)
    (x : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ Um ℤ Int.instCommRing.toRing
      Linear.preadditiveIntLinear Um X n) :
    X.integralCohomologyEquiv n ((X.uliftIntegralCohomologyIso n).hom x) =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℤ X).1).hom x := by
  have aux (L : Linear ℤ (ModuleCat.{0} ℤ)) (q : L = ModuleCat.instLinear)
      (a : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ Um ℤ Int.instCommRing.toRing L Um X n)
      (b : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ Um ℤ Int.instCommRing.toRing
        ModuleCat.instLinear Um X n) (h : HEq a b) :
      TopCat.singularCohomologyLinearCongr q X Zm Zm n
        (X.singularCohomologyChainCoefficientMap ℤ Zm uliftIntIso.inv n
          (X.singularCohomologyValueMap Um ℤ uliftIntIso.hom n a)) =
        HomologicalComplex.homologyMap (singularCochainULiftIso ℤ X).1.hom n b := by
    subst L
    obtain rfl := eq_of_heq h
    have hi : uliftIntIso = (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso := by
      apply Iso.ext
      ext z
      exact uliftIntIso_hom_apply z
    rw [TopCat.singularCohomologyLinearCongr_refl, LinearEquiv.refl_apply, hi,
      singularCochainULiftIso_homologyMap_eq_value_chain, ConcreteCategory.comp_apply]
  rw [TopCat.integralCohomologyEquiv_apply_eq_linearCongr, Iso.symm_hom,
    integralCoeffIso_inv_eq_uliftIntIso_inv, TopCat.uliftIntegralCohomologyIso_hom]
  exact aux Linear.preadditiveIntLinear (Subsingleton.elim _ _) x x HEq.rfl

end HodgeAtoms
