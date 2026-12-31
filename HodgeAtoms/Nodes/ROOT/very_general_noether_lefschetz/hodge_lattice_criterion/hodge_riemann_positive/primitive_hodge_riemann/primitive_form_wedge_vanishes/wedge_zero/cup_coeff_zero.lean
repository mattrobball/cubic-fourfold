module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.cup_compatibility

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- If the cup product of two singular cohomology classes with coefficients in a commutative
ring `k` vanishes, then the cup product of their images under coefficient change along any
ring homomorphism `φ : k →+* k'` also vanishes. -/
theorem singularCup_realToComplex_zero
    {k k' : Type} [CommRing k] [CommRing k'] (φ : k →+* k')
    (T : TopCat.{0}) (p q : ℕ)
    (a : T.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (b : T.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q)
    (hcup : T.singularCup k
      (MonoidalCategory.leftUnitor (ModuleCat.of k k)).inv
      (MonoidalCategory.leftUnitor (ModuleCat.of k k)).hom
      p q (p + q) rfl a b = 0) :
    T.singularCup k'
      (MonoidalCategory.leftUnitor (ModuleCat.of k' k')).inv
      (MonoidalCategory.leftUnitor (ModuleCat.of k' k')).hom
      p q (p + q) rfl
      (((HomologicalComplex.homologyFunctor _ _ p).mapIso
          (singularCochainULiftIso k' T).1).hom
        ((singularCoefficientChange φ T).1.2 p
          (((HomologicalComplex.homologyFunctor _ _ p).mapIso
            (singularCochainULiftIso k T).1).inv a)))
      (((HomologicalComplex.homologyFunctor _ _ q).mapIso
          (singularCochainULiftIso k' T).1).hom
        ((singularCoefficientChange φ T).1.2 q
          (((HomologicalComplex.homologyFunctor _ _ q).mapIso
            (singularCochainULiftIso k T).1).inv b))) = 0 := by
  let EU : ∀ (K : Type) [CommRing K] (n : ℕ),
      T.singularCohomology (ModuleCat.of K (ULift.{0} K)) K
        (ModuleCat.of K (ULift.{0} K)) n ≅
      T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n :=
    fun K _ n => (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (singularCochainULiftIso K T).1
  have hcompat := (singularCoefficientChange_cup T φ p q a b).symm
  dsimp only at hcompat
  rw [hcompat, hcup]
  rw [(EU k (p + q)).inv.hom.map_zero]
  rw [((singularCoefficientChange φ T).1.2 (p + q)).hom.map_zero]
  exact (EU k' (p + q)).hom.hom.map_zero

end HodgeAtoms
