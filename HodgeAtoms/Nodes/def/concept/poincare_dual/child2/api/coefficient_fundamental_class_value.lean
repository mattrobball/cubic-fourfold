module
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public section

namespace HodgeAtoms

open CategoryTheory

private lemma restrictScalarsHomologyMap_eq_general_aux
    (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (c1 : ModuleCat.of ℤ ℤ ⟶ (ModuleCat.restrictScalars (Int.castRingHom R)).obj (ModuleCat.of R R))
    (hc1 : ∀ a : ℤ, c1.hom a = Int.castRingHom R a)
    (m : (TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ) ⟶
      ((ModuleCat.restrictScalars (Int.castRingHom R)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)))
    (hm : m = ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map c1).app (TopCat.toSSet.obj X) ≫
      (SSet.chainComplexFunctorObjCompMapIso (ModuleCat.restrictScalars (Int.castRingHom R))
        (ModuleCat.of R R)).inv.app (TopCat.toSSet.obj X)) :
    (TauCeti.uliftIntHomologyIso X n).hom ≫
      HomologicalComplex.homologyMap m n ≫
        ((((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).sc n).mapHomologyIso
          (ModuleCat.restrictScalars (Int.castRingHom R))).hom =
    X.restrictScalarsHomologyMap (Int.castRingHom R)
      (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom R)) n := by
  let ρ := Int.castRingHom R
  have hcoeff : TauCeti.uliftIntIso.hom ≫ c1 = ModuleCat.uliftUnitToRestrictScalars ρ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, TauCeti.uliftIntIso_hom_apply]
    exact (hc1 x.down).trans (ModuleCat.uliftUnitToRestrictScalars_apply ρ x).symm
  have hchain :
      ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map TauCeti.uliftIntIso.hom).app
          (TopCat.toSSet.obj X) ≫ m =
      X.restrictScalarsChainMap ρ (ModuleCat.uliftUnitToRestrictScalars ρ) := by
    apply HomologicalComplex.hom_ext
    intro k
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [hm, TopCat.ιChainComplex_restrictScalarsChainMap_f]
    simp only [HomologicalComplex.comp_f]
    simp
    rw [← Category.assoc, hcoeff]
  rw [TopCat.restrictScalarsHomologyMap_eq, ← hchain, HomologicalComplex.homologyMap_comp,
    Category.assoc, TauCeti.uliftIntHomologyIso_hom,
    Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app]
  rfl

/-- The coefficient fundamental class is the image of the integral fundamental class
under the homology map induced by the canonical coefficient map `ℤ → R`. -/
@[blueprint "coefficient_fundamental_class_value"]
theorem coefficientFundamentalClass_value
    (R : Type) [CommRing R] (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] [CompactSpace M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n) :
    coefficientFundamentalClass R n M o =
      (generalChainCoefficientChange.1 (Int.castRingHom R)).2.2.2.1
        (TopCat.of M) n
        ((TauCeti.uliftIntHomologyIso (TopCat.of M) n).hom
          (o.fundamentalClass (Module.finrank_fin_fun ℝ))) := by
  rw [coefficientFundamentalClass.eq_def]
  let ρ := Int.castRingHom R
  let X := TopCat.of M
  have hspec := generalChainCoefficientChange.2.1 ρ
  have hhom := restrictScalarsHomologyMap_eq_general_aux R X n
    (generalChainCoefficientChange.1 ρ).1 hspec.1
    ((generalChainCoefficientChange.1 ρ).2.1 X) (hspec.2.1 X)
  rw [TauCeti.HomologicalOrientation.fundamentalClassOver_def]
  have hpt := ConcreteCategory.congr_hom hhom (o.fundamentalClass (Module.finrank_fin_fun ℝ))
  refine hpt.symm.trans ?_
  have h11 := hspec.2.2.2.2.2.2.2.2.2.2.1 X n
  simp only [Iso.symm_inv,
    CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app] at h11
  change (HomologicalComplex.homologyMap ((generalChainCoefficientChange.1 ρ).2.1 X) n ≫
      (((AlgebraicTopology.Singular.SingularChainComplex R X).sc n).mapHomologyIso
        (ModuleCat.restrictScalars ρ)).hom)
      ((TauCeti.uliftIntHomologyIso X n).hom (o.fundamentalClass (Module.finrank_fin_fun ℝ))) =
    (generalChainCoefficientChange.1 ρ).2.2.2.1 X n
      ((TauCeti.uliftIntHomologyIso X n).hom (o.fundamentalClass (Module.finrank_fin_fun ℝ)))
  rw [h11]
  rfl

end HodgeAtoms
