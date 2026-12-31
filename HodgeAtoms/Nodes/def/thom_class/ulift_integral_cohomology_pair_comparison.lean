module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator
public import SymplecticGeometry.AlgebraicTopology.Cohomology.PairChangeOfCoefficients
import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator.api
import TauCeti.CategoryTheory.Linear.Int

public section

open CategoryTheory Module TauCeti

namespace HodgeAtoms

attribute [-instance] CategoryTheory.Linear.preadditiveIntLinear

local notation "Zm" => (ModuleCat.of ℤ ℤ)
local notation "Um" => (ModuleCat.of ℤ (ULift ℤ))

/-- The relative integral comparison `TopPair.uliftIntegralCohomologyEquiv` agrees with the
pair `ULift` isomorphism `singularCohomologyPairULiftIso`. -/
@[blueprint "ulift_integral_cohomology_pair_comparison"]
theorem uliftIntegralCohomologyEquiv_eq_pairULiftIso (P : TopPair.{0}) (n : ℕ)
    (x : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ P Um ℤ Int.instCommRing.toRing
      Linear.preadditiveIntLinear Um n) :
    P.uliftIntegralCohomologyEquiv n x = (singularCohomologyPairULiftIso ℤ ℤ P n).hom x := by
  have aux (L : Linear ℤ (ModuleCat.{0} ℤ)) (q : L = ModuleCat.instLinear)
      (a : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ P Um ℤ Int.instCommRing.toRing L Um n)
      (b : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ P Um ℤ Int.instCommRing.toRing
        ModuleCat.instLinear Um n) (h : HEq a b) :
      TopPair.singularCohomologyLinearCongr q P Zm Zm n
        (P.singularCohomologyChainCoefficientMap ℤ Zm TauCeti.uliftIntIso.inv n
          (P.singularCohomologyValueMap Um ℤ TauCeti.uliftIntIso.hom n a)) =
        (singularCohomologyPairULiftIso ℤ ℤ P n).hom b := by
    subst L
    obtain rfl := eq_of_heq h
    have hi : TauCeti.uliftIntIso = (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso := by
      apply Iso.ext
      ext z
      exact TauCeti.uliftIntIso_hom_apply z
    rw [TopPair.singularCohomologyLinearCongr_refl, LinearEquiv.refl_apply, hi,
      singularCohomologyPairULiftIso_hom_eq_value_chain, ConcreteCategory.comp_apply]
  exact (TopPair.uliftIntegralCohomologyEquiv_apply P n x).trans
    (aux Linear.preadditiveIntLinear (Subsingleton.elim _ _) x x HEq.rfl)

end HodgeAtoms
