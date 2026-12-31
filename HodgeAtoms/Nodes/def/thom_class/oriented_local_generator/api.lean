module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator
import all HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator
public import SymplecticGeometry.AlgebraicTopology.Cohomology.PairChangeOfCoefficients

public section

open CategoryTheory HomologicalComplex

namespace HodgeAtoms

attribute [-instance] CategoryTheory.Linear.preadditiveIntLinear in
/-- The relative ULift comparison is the change of cochain values along
`ULift.moduleEquiv`, followed by the change of chain coefficients along its inverse.
`ModuleCat.instLinear` is the structure already stored on `singularCohomologyPairULiftIso`;
the duplicate preadditive structure is set aside only for this statement. -/
theorem singularCohomologyPairULiftIso_hom_eq_value_chain (P : TopPair.{0}) (n : ℕ) :
    (singularCohomologyPairULiftIso ℤ ℤ P n).hom =
      TopPair.singularCohomologyValueMap P (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          ((ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso.hom) n ≫
        TopPair.singularCohomologyChainCoefficientMap P ℤ (ModuleCat.of ℤ ℤ)
          ((ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso.inv) n := by
  let BU : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let BZ : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let e : BU ≅ BZ := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
  let c :=
    ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map e.inv).app (TopPair.toSSetPair.obj P)
  let f := (P.singularChainComplex BU).linearYonedaObjMap ℤ e.hom
  let g := (TauCeti.ChainComplex.linearYonedaFunctor ℤ BZ).map c.op
  have hr : (singularCohomologyPairULiftIso ℤ ℤ P n).hom = homologyMap (f ≫ g) n := by
    rfl
  rw [hr, homologyMap_comp f g n]
  rfl


/-- The inverse comparison on cohomology is induced by the inverse on cochains. -/
theorem singularCohomologyPairULiftIso_inv_eq (k : Type) [CommRing k]
    (P : TopPair.{0}) (n : ℕ) :
    (singularCohomologyPairULiftIso k k P n).inv =
      homologyMap (singularCochainPairULiftIso k k P).inv n := by
  rfl

/-- Lifting both coefficient objects leaves the value on an ambient simplex unchanged. -/
theorem singularCochainPairULiftIso_inv_eval (k : Type) [CommRing k] (P : TopPair.{0}) :
    let B := ModuleCat.of k k
    let U := ModuleCat.of k (ULift.{0} k)
    let X := TopCat.toSSet.obj P.fst
    ∀ (n : ℕ) (f : (P.singularChainComplex B).X n ⟶ B)
      (σ : X.obj (Opposite.op (SimplexCategory.mk n))),
      (((X.ιChainComplex (R := U) σ ≫ (P.singularChainComplexπ U).f n) ≫
        (((singularCochainPairULiftIso k k P).inv.f n).hom f :
          (P.singularChainComplex U).X n ⟶ U)).hom (ULift.up 1)).down =
        ((X.ιChainComplex (R := B) σ ≫ (P.singularChainComplexπ B).f n) ≫ f).hom 1 := by
  intro B U X n f σ
  let e : U ≅ B := (ULift.moduleEquiv (R := k) (M := k)).toModuleIso
  let a := ((SSet.chainComplexFunctor (ModuleCat.{0} k)).map e.hom).app X
  let b := ((SSetPair.chainComplexFunctor (ModuleCat.{0} k)).map e.hom).app
    (TopPair.toSSetPair.obj P)
  have hπ : (P.singularChainComplexπ U).f n ≫ b.f n =
      a.f n ≫ (P.singularChainComplexπ B).f n := by
    have h := P.singularChainComplexπ_coefficient_naturality e.hom
    rw [TauCeti.singularChainComplexFunctor_map_app] at h
    exact congrArg (fun m ↦ m.f n) h.symm
  have hι : X.ιChainComplex (R := U) σ ≫ a.f n = e.hom ≫ X.ιChainComplex (R := B) σ := by
    simp [a, SSet.chainComplexFunctor, SSet.ιChainComplex]
  have hf : (((singularCochainPairULiftIso k k P).inv.f n).hom f :
      (P.singularChainComplex U).X n ⟶ U) = b.f n ≫ f ≫ e.inv := by
    let c := (TauCeti.ChainComplex.linearYonedaFunctor k B).map b.op
    let d := (P.singularChainComplex U).linearYonedaObjMap k e.inv
    have h : (singularCochainPairULiftIso k k P).inv = c ≫ d := by rfl
    have h₁ : ((c.f n).hom f : (P.singularChainComplex U).X n ⟶ B) = b.f n ≫ f :=
      TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply
        (X := Opposite.op (P.singularChainComplex B))
        (X' := Opposite.op (P.singularChainComplex U)) k B b.op n f
    rw [h]
    exact ((P.singularChainComplex U).linearYonedaObjMap_f_hom_apply k e.inv n
      ((c.f n).hom f)).trans ((congrArg (· ≫ e.inv) h₁).trans (Category.assoc _ _ _))
  have hchain : (X.ιChainComplex (R := U) σ ≫ (P.singularChainComplexπ U).f n) ≫ b.f n =
      e.hom ≫ X.ιChainComplex (R := B) σ ≫ (P.singularChainComplexπ B).f n := by
    exact (Category.assoc _ _ _).trans ((congrArg (X.ιChainComplex (R := U) σ ≫ ·) hπ).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (P.singularChainComplexπ B).f n)
        hι).trans (Category.assoc _ _ _))))
  rw [hf]
  erw [← Category.assoc _ (b.f n), hchain]
  rfl

/-- Lifting chain and value coefficients in relative cohomology commutes with pullback. -/
theorem singularCohomologyPairULiftIso_inv_naturality (k : Type) [CommRing k]
    {P Q : TopPair.{0}} (g : P ⟶ Q) (n : ℕ) :
    let B := ModuleCat.of k k
    let U := ModuleCat.of k (ULift.{0} k)
    TopPair.singularCohomologyMap (R := B) (k := k) (M := B) g n ≫
        (singularCohomologyPairULiftIso k k P n).inv =
      (singularCohomologyPairULiftIso k k Q n).inv ≫
        TopPair.singularCohomologyMap (R := U) (k := k) (M := U) g n := by
  intro B U
  let e : U ≅ B := (ULift.moduleEquiv (R := k) (M := k)).toModuleIso
  have factor (X : TopPair.{0}) :
      (singularCohomologyPairULiftIso k k X n).inv =
        X.singularCohomologyChainCoefficientMap k B e.hom n ≫
          X.singularCohomologyValueMap U k e.inv n := by
    let b := ((SSetPair.chainComplexFunctor (ModuleCat.{0} k)).map e.hom).app
      (TopPair.toSSetPair.obj X)
    let c := (TauCeti.ChainComplex.linearYonedaFunctor k B).map b.op
    let d := (X.singularChainComplex U).linearYonedaObjMap k e.inv
    have hr : (singularCohomologyPairULiftIso k k X n).inv = homologyMap (c ≫ d) n := by rfl
    exact hr.trans (homologyMap_comp c d n)
  have hv : TopPair.singularCohomologyMap (R := U) (k := k) (M := B) g n ≫
        P.singularCohomologyValueMap U k e.inv n =
      Q.singularCohomologyValueMap U k e.inv n ≫ TopPair.singularCohomologyMap g n := by
    rw [TopPair.singularCohomologyValueMap, TopPair.singularCohomologyValueMap,
      TopPair.singularCohomologyMap, TopPair.singularCohomologyMap, ← homologyMap_comp,
      ← homologyMap_comp]
    exact congrArg (fun m ↦ homologyMap m n)
      (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k
        (TopPair.singularChainComplexMap g U) e.inv).symm
  rw [factor P, factor Q, ← Category.assoc,
    TopPair.singularCohomologyChainCoefficientMap_naturality, Category.assoc, hv,
    Category.assoc]

end HodgeAtoms
