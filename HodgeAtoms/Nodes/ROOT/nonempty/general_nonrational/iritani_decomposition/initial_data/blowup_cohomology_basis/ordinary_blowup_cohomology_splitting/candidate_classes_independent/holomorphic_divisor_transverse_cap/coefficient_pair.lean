module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars
public import SymplecticGeometry.AlgebraicTopology.Singular.RestrictScalars
public import TauCeti.AlgebraicTopology.Singular.Relative

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- **Change of coefficients and the map to relative homology.** For a pair `P`, changing the
coefficients of a class of the ambient space and then passing to the homology of the pair is
passing to the homology of the pair and then changing coefficients. -/
theorem singularHomologyπ_restrictScalarsHomologyMap {R k : Type} [CommRing R] [CommRing k]
    (f : R →+* k) {T : ModuleCat.{0} R}
    (c : T ⟶ (ModuleCat.restrictScalars.{0} f).obj (𝟙_ (ModuleCat.{0} k))) (P : TopPair.{0})
    (n : ℕ) :
    P.singularHomologyπ T n ≫
        SSetPair.restrictScalarsHomologyMap f c (TopPair.toSSetPair.obj P) n =
      TopCat.restrictScalarsHomologyMap P.fst f c n ≫
        (ModuleCat.restrictScalars.{0} f).map (P.singularHomologyπ (𝟙_ (ModuleCat.{0} k)) n) := by
  have hc : P.singularChainComplexπ T ≫
        SSetPair.restrictScalarsChainMap f c (TopPair.toSSetPair.obj P) =
      TopCat.restrictScalarsChainMap P.fst f c ≫
        ((ModuleCat.restrictScalars.{0} f).mapHomologicalComplex _).map
          (P.singularChainComplexπ (𝟙_ (ModuleCat.{0} k))) := by
    refine (SSetPair.chainComplexπ_restrictScalarsChainMap f c (TopPair.toSSetPair.obj P)).trans
      (congrArg (· ≫ ((ModuleCat.restrictScalars.{0} f).mapHomologicalComplex _).map
        (P.singularChainComplexπ (𝟙_ (ModuleCat.{0} k)))) ?_)
    exact (TopCat.restrictScalarsChainMap_eq_sSet_restrictScalarsChainMap P.fst f c).symm
  rw [SSetPair.restrictScalarsHomologyMap_def, TopCat.restrictScalarsHomologyMap_eq]
  refine (HomologicalComplex.homologyMap_comp_assoc _ _ _ _).symm.trans
    ((congrArg (fun t ↦ HomologicalComplex.homologyMap t n ≫ _) hc).trans
      ((HomologicalComplex.homologyMap_comp_assoc _ _ _ _).trans ?_))
  exact (congrArg (_ ≫ ·)
    (((ModuleCat.restrictScalars.{0} f).mapHomologicalComplexCompHomologyFunctorIso _
      n).hom.naturality (P.singularChainComplexπ (𝟙_ (ModuleCat.{0} k))))).trans
    (Category.assoc _ _ _).symm

/-- The change of coefficients on the homology of pairs is natural in the pair. -/
theorem singularHomologyMap_restrictScalarsHomologyMap {R k : Type} [CommRing R] [CommRing k]
    (f : R →+* k) {T : ModuleCat.{0} R}
    (c : T ⟶ (ModuleCat.restrictScalars.{0} f).obj (𝟙_ (ModuleCat.{0} k))) {P Q : TopPair.{0}}
    (h : P ⟶ Q) (n : ℕ) (z : (P.singularHomology T n : ModuleCat.{0} R)) :
    TopPair.singularHomologyMap h (𝟙_ (ModuleCat.{0} k)) n
        (SSetPair.restrictScalarsHomologyMap f c (TopPair.toSSetPair.obj P) n z) =
      SSetPair.restrictScalarsHomologyMap f c (TopPair.toSSetPair.obj Q) n
        (TopPair.singularHomologyMap h T n z) :=
  (ConcreteCategory.congr_hom (SSetPair.restrictScalarsHomologyMap_naturality f c
    (TopPair.toSSetPair.map h) n) z).symm

end HodgeAtoms
