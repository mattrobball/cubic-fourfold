module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import TauCeti.AlgebraicTopology.Singular.Basic

public section

open AlgebraicTopology CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- The homology square for restriction of scalars along `ℤ → ℚ`: the restricted-scalars
homology map for a coefficient morphism `b` is the singular homology map of `b` followed by
the inverse singular-homology comparison for restriction of scalars. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.rational_projectivization_euler_cap.restrict_homology"]
theorem rationalProjectivizationEulerCapRestrictHomology
    (X : TopCat.{0}) (φ : ℤ →+* ℚ) {M : ModuleCat.{0} ℤ}
    (b : M ⟶ (ModuleCat.restrictScalars φ).obj (ModuleCat.of ℚ ℚ)) (k : ℕ) :
    X.restrictScalarsHomologyMap φ b k =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).map b).app X) ≫
        ((ModuleCat.restrictScalars φ).singularHomologyFunctorObjCompIso
          (ModuleCat.of ℚ ℚ) k).inv.app X := by
  have hchain :
      (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map b).app
          (TopCat.toSSet.obj X)) ≫
        ((SSet.chainComplexFunctorObjCompMapIso (ModuleCat.restrictScalars φ)
          (ModuleCat.of ℚ ℚ)).inv.app (TopCat.toSSet.obj X)) =
        X.restrictScalarsChainMap φ b := by
    apply HomologicalComplex.hom_ext
    intro m
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [HomologicalComplex.comp_f, ← Category.assoc,
      SSet.ιChainComplex_chainComplexFunctor_map_app_f, Category.assoc,
      SSet.ιChainComplex_chainComplexFunctorObjCompMapIso_inv_app_f]
    exact (TopCat.ιChainComplex_restrictScalarsChainMap_f X φ b σ).symm
  have hhom :
      HomologicalComplex.homologyMap (X.restrictScalarsChainMap φ b) k =
        HomologicalComplex.homologyMap
            (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map b).app
              (TopCat.toSSet.obj X)) k ≫
          HomologicalComplex.homologyMap
            ((SSet.chainComplexFunctorObjCompMapIso (ModuleCat.restrictScalars φ)
              (ModuleCat.of ℚ ℚ)).inv.app (TopCat.toSSet.obj X)) k := by
    rw [← HomologicalComplex.homologyMap_comp, hchain]
  have hmap := TauCeti.singularHomologyFunctor_map_app b k X
  have hinv := CategoryTheory.Functor.singularHomologyFunctorObjCompIso_inv_app
    (ModuleCat.restrictScalars φ) (ModuleCat.of ℚ ℚ) k X
  have hchainInv := CategoryTheory.Functor.singularChainComplexFunctorObjCompMapIso_inv_app
    (ModuleCat.restrictScalars φ) (ModuleCat.of ℚ ℚ) X
  have hsecond :
      HomologicalComplex.homologyMap
          ((SSet.chainComplexFunctorObjCompMapIso (ModuleCat.restrictScalars φ)
            (ModuleCat.of ℚ ℚ)).inv.app (TopCat.toSSet.obj X)) k ≫
        (Functor.mapHomologicalComplexCompHomologyFunctorIso
          (ModuleCat.restrictScalars φ) (ComplexShape.down ℕ) k).hom.app
          ((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} ℚ))) =
        ((ModuleCat.restrictScalars φ).singularHomologyFunctorObjCompIso
          (ModuleCat.of ℚ ℚ) k).inv.app X := by
    rw [hchainInv] at hinv
    exact hinv.symm
  have hleft := TopCat.restrictScalarsHomologyMap_eq X φ b k
  rw [hleft, hhom, Category.assoc, ← hmap, hsecond]
  exact rfl

end HodgeAtoms
