module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.ulift_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

import HodgeAtoms.Nodes.change.euler_zero_locus_cap_rank_two_cap_standard_bridge

public section

open AlgebraicTopology CategoryTheory MonoidalCategory

namespace HodgeAtoms

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

local notation "ZZ" => ModuleCat.of ℤ (ULift ℤ : Type)

/-- Postcomposition with the integral lift isomorphism on singular cohomology has
the same effect for the module-category and preadditive integral linear structures. -/
theorem linearYonedaObjMap_int_linear (X : TopCat.{0}) (n : ℕ) :
    HomologicalComplex.homologyMap
      (@ChainComplex.linearYonedaObjMap (ModuleCat ℤ) _ _ _ _ ℤ Int.instCommRing.toRing _
        (@ModuleCat.instLinear ℤ Int.instCommRing)
        ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)) _ _
        TauCeti.uliftIntIso.hom) n =
      HomologicalComplex.homologyMap
        (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap
          ℤ TauCeti.uliftIntIso.hom) n := by
  refine congrArg (fun f => HomologicalComplex.homologyMap f n) ?_
  ext k f
  exact (@ChainComplex.linearYonedaObjMap_f_hom_apply (ModuleCat ℤ) _ _ _ _ ℤ
        Int.instCommRing.toRing _ (@ModuleCat.instLinear ℤ Int.instCommRing)
        ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)) _ _
        TauCeti.uliftIntIso.hom k f).trans
      (@ChainComplex.linearYonedaObjMap_f_hom_apply (ModuleCat ℤ) _ _ _ _ ℤ _ _ _
        ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)) _ _
        TauCeti.uliftIntIso.hom k f).symm

/-- Changing singular chains from integral to lifted integral coefficients gives
the same map on lifted integral cohomology for both integral linear structures. -/
theorem singularCohomologyChainCoefficientIso_int_linear (X : TopCat.{0}) (n : ℕ) :
    (@TopCat.singularCohomologyChainCoefficientIso (ModuleCat ℤ) _ _ _ _ _
        X ℤ Int.instCommRing.toRing (@ModuleCat.instLinear ℤ Int.instCommRing)
        ZZ TauCeti.uliftIntIso.symm n).hom =
      (X.singularCohomologyChainCoefficientIso ℤ ZZ
        TauCeti.uliftIntIso.symm n).hom := by
  rw [TopCat.singularCohomologyChainCoefficientIso_hom,
    TopCat.singularCohomologyChainCoefficientIso_hom]
  refine congrArg (fun f => HomologicalComplex.homologyMap f n) ?_
  ext i g
  let t := (((SSet.chainComplexFunctor (ModuleCat ℤ)).map TauCeti.uliftIntIso.inv).app
      (TopCat.toSSet.obj X)).op
  exact (@TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply (ModuleCat ℤ) _ _ _ _ ℤ
      Int.instCommRing.toRing _ (@ModuleCat.instLinear ℤ Int.instCommRing) ZZ _ _ t i g).trans
    (@TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply (ModuleCat ℤ) _ _ _ _ ℤ
      Int.instRing _ CategoryTheory.Linear.preadditiveIntLinear ZZ _ _ t i g).symm

/-- The integral lift on cochains factors through the change of chains followed
by the change of values, for the module category linear structure. -/
theorem singularCochainULiftIso_int_hom_instLinear (X : TopCat.{0}) (n : ℕ) :
    (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 n).hom =
      (@TopCat.singularCohomologyChainCoefficientIso (ModuleCat ℤ) _ _ _ _ _
        X ℤ Int.instCommRing.toRing (@ModuleCat.instLinear ℤ Int.instCommRing)
        ZZ TauCeti.uliftIntIso.symm n).hom ≫
      HomologicalComplex.homologyMap
        (@ChainComplex.linearYonedaObjMap (ModuleCat ℤ) _ _ _ _ ℤ Int.instCommRing.toRing _
          (@ModuleCat.instLinear ℤ Int.instCommRing)
          ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)) _ _
          TauCeti.uliftIntIso.hom) n := by
  have hIsoEq : TauCeti.uliftIntIso =
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso := by
    apply CategoryTheory.Iso.ext
    ext y
    rw [TauCeti.uliftIntIso_hom_apply]
    simp
  have h := transBridge ℤ X n
  rw [← hIsoEq] at h
  exact h

/-- The value change in the integral cochain lift can be expressed using
the canonical preadditive linear structure. -/
theorem singularCochainULiftIso_int_hom_changeValues (X : TopCat.{0}) (n : ℕ) :
    (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 n).hom =
      (@TopCat.singularCohomologyChainCoefficientIso (ModuleCat ℤ) _ _ _ _ _
        X ℤ Int.instCommRing.toRing (@ModuleCat.instLinear ℤ Int.instCommRing)
        ZZ TauCeti.uliftIntIso.symm n).hom ≫
      HomologicalComplex.homologyMap
        (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap
          ℤ TauCeti.uliftIntIso.hom) n := by
  refine (singularCochainULiftIso_int_hom_instLinear X n).trans ?_
  exact congrArg (fun t => _ ≫ t) (linearYonedaObjMap_int_linear X n)

/-- In the canonical preadditive integral linear structure the cochain lift
still acts by changing the chains first and the values second. -/
theorem singularCochainULiftIso_int_hom (X : TopCat.{0}) (n : ℕ) :
    (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 n).hom =
      (X.singularCohomologyChainCoefficientIso ℤ ZZ TauCeti.uliftIntIso.symm n).hom ≫
      HomologicalComplex.homologyMap
        (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap
          ℤ TauCeti.uliftIntIso.hom) n := by
  refine (singularCochainULiftIso_int_hom_changeValues X n).trans ?_
  exact congrArg (fun t => t ≫ _) (singularCohomologyChainCoefficientIso_int_linear X n)

end HodgeAtoms
