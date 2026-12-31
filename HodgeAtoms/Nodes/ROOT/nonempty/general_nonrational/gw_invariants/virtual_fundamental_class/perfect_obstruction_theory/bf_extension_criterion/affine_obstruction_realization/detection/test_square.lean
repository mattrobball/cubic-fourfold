module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.ringed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.affine_paste.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleCoefficientMap.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)
set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (algebraicSpace_isDeligneMumford (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj _))
    (algebraicSpace_isDeligneMumford (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj _))
set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

open scoped Bicategory Pseudofunctor.StrongTrans

local notation "D(" X ")" => schemeStack_isDeligneMumford X
local notation "Rep(" X ")" => StackInGroupoids.toSchPseudofunctor (schemeStack X)

/-- Paste a descent square with a projection square and reassociate the shifts. -/
theorem evaluation_projection_square {A B : Type*} [Category* A] [Category* B]
    (P : A ⥤ B) {L X X' M M' : A} {K Y Y' N N' : B}
    (x : L ⟶ X) (q : X ⟶ X') (r : X' ⟶ M) (s : M ⟶ M')
    (b : P.obj X ⟶ Y) (q' : Y ⟶ Y') (r' : Y' ⟶ N) (s' : N ⟶ N')
    (v : P.obj M' ⟶ N') (z : P.obj L ⟶ K) (y : K ⟶ Y)
    (h : P.map x ≫ b = z ≫ y)
    (hc : P.map (q ≫ r ≫ s) ≫ v = b ≫ q' ≫ r' ≫ s') :
    P.map ((x ≫ q ≫ r) ≫ s) ≫ v = z ≫ (y ≫ q' ≫ r') ≫ s' := by
  rw [Category.assoc, Category.assoc q, P.map_comp, Category.assoc, hc, ← Category.assoc, h,
    Category.assoc z, Category.assoc y, Category.assoc q']

set_option backward.isDefEq.respectTransparency false in
/-- Compare conormal projections after an arbitrary square of thickenings. -/
theorem conormal_projection_square
    {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {a : T ⟶ U} {b : T' ⟶ U'} {j : U ⟶ U'}
    (hi : IsSquareZeroThickening i) (hj : IsSquareZeroThickening j)
    (w : a ≫ j = i ≫ b)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(T)))]
    (L : DerivedCategory (SheafOfModules.{u + 1} (O(U))))
    (d : L ⟶ dmEtaleCotangentComplex (schemeStackMap j)
      (schemeStack_isDeligneMumford U) (schemeStack_isDeligneMumford U')) :
    let P := ringedToposTotalLeftPullback _ _ (Morph a)
    let k := squareZeroEtaleCoefficientMap hj hi w
    let Li := dmEtaleCotangentComplex (schemeStackMap i)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T')
    let Lj := dmEtaleCotangentComplex (schemeStackMap j)
      (schemeStack_isDeligneMumford U) (schemeStack_isDeligneMumford U')
    let qi := (DerivedCategory.TStructure.t.truncGEπ (-1)).app Li ≫
      (cotangentSquareZeroQuotientTruncation (Morph i).structureMap
        (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom
    let qj := (DerivedCategory.TStructure.t.truncGEπ (-1)).app Lj ≫
      (cotangentSquareZeroQuotientTruncation (Morph j).structureMap
        (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).hom
    let si := ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app
      (comparisonIdeal i)
    let sj := ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app
      (comparisonIdeal j)
    let bc := ringedToposCotangentBaseChange (Morph j) (Morph i) (Morph b) (Morph a)
      (squareZeroSchemeEtaleSquare_exists w).choose
    P.map ((d ≫ qj) ≫ sj) ≫ ringedToposSinglePullbackComparison (Morph a) (-1) (comparisonIdeal j) ≫
        (DerivedCategory.singleFunctor _ (-1)).map k =
      P.map d ≫ (bc ≫ qi) ≫ si := by
  exact evaluation_projection_square (ringedToposTotalLeftPullback _ _ (Morph a)) d
    ((DerivedCategory.TStructure.t.truncGEπ (-1)).app
      (dmEtaleCotangentComplex (schemeStackMap j) (D(U)) (D(U'))))
    (cotangentSquareZeroQuotientTruncation (Morph j).structureMap
      (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).hom
    (((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app (comparisonIdeal j))
    (ringedToposCotangentBaseChange (Morph j) (Morph i) (Morph b) (Morph a)
      (squareZeroSchemeEtaleSquare_exists w).choose)
    ((DerivedCategory.TStructure.t.truncGEπ (-1)).app
      (dmEtaleCotangentComplex (schemeStackMap i) (D(T)) (D(T'))))
    (cotangentSquareZeroQuotientTruncation (Morph i).structureMap
      (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom
    (((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app (comparisonIdeal i))
    (ringedToposSinglePullbackComparison (Morph a) (-1) (comparisonIdeal j) ≫
      (DerivedCategory.singleFunctor _ (-1)).map (squareZeroEtaleCoefficientMap hj hi w))
    ((ringedToposTotalLeftPullback _ _ (Morph a)).map d)
    (ringedToposCotangentBaseChange (Morph j) (Morph i) (Morph b) (Morph a)
      (squareZeroSchemeEtaleSquare_exists w).choose) rfl (squareZeroEtaleCoefficientMap_eq hj hi w)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the normalized obstruction under a map of thickenings.
Only the forward comparison needs to hold, so the square need not be a pushout. -/
theorem affine_test_obstruction_square
    {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {a : T ⟶ U} {b : T' ⟶ U'} {j : U ⟶ U'}
    (hi : IsSquareZeroThickening i) (hj : IsSquareZeroThickening j)
    (w : a ≫ j = i ≫ b)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(T)))]
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {q : Rep(U) ⟶ S.toSchPseudofunctor} {v : Rep(U') ⟶ S.toSchPseudofunctor}
    {t : Rep(T') ⟶ S.toSchPseudofunctor}
    (e : @Iso (Rep(U) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(U)) S.toSchPseudofunctor) ((schemeStackMap j).vcomp v) q)
    (d : @Iso (Rep(T') ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(T')) S.toSchPseudofunctor) ((schemeStackMap b).vcomp v) t)
    (γ : @Iso (Rep(T) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(T)) S.toSchPseudofunctor)
      ((schemeStackMap a).vcomp q) ((schemeStackMap i).vcomp t))
    (hw : (schemeStackMap a ≫ schemeStackMap j : Rep(T) ⟶ Rep(U')) =
      (schemeStackMap i ≫ schemeStackMap b : Rep(T) ⟶ Rep(U')))
    (hg : @pushoutOverlap SchPseudofunctor.{u} _ (Rep(T)) (Rep(U)) (Rep(T')) (Rep(U'))
      S.toSchPseudofunctor (schemeStackMap a) (schemeStackMap i) (schemeStackMap j)
      (schemeStackMap b) hw v q t e d = γ)
    (A : RelativeDmCotangentPresentation (X := schemeStack U) (S := S) q)
    (B : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack U') (schemeStackMap j))
    (C : RelativeDmCotangentPresentation (X := schemeStack T) (S := S) ((schemeStackMap a).vcomp q))
    (E : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T') (schemeStackMap i)) :
    let F := ringedToposTotalLeftPullback _ _ (Morph a)
    let x := (dmDerivedPullbackIdentityIso (schemeStack U) (D(U))).inv.app
      (A.cotangentObject (D(U)) hS) ≫
      (RelativeDmCotangentDescent (D(U)) (D(U)) hS (D(U')).isAlgebraicStack q
        (schemeStackMap j) (𝟙 (Rep(U))) v (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ e.symm) A B).val ≫
      (schemeCotangentPresentationIso j B).inv
    let y := (dmDerivedPullbackIdentityIso (schemeStack T) (D(T))).inv.app
      (C.cotangentObject (D(T)) hS) ≫
      (RelativeDmCotangentDescent (D(T)) (D(T)) hS (D(T')).isAlgebraicStack
        ((schemeStackMap a).vcomp q) (schemeStackMap i) (𝟙 (Rep(T))) t
        (Bicategory.leftUnitor (a := Rep(T)) (b := S.toSchPseudofunctor) ((schemeStackMap a).vcomp q) ≪≫ γ) C E).val ≫ (schemeCotangentPresentationIso i E).inv
    let z := (RelativeDmCotangentDescent (D(U)) (D(T)) hS hS q
      ((schemeStackMap a).vcomp q) (schemeStackMap a) (𝟙 S.toSchPseudofunctor)
      (Bicategory.rightUnitor (a := Rep(T)) (b := S.toSchPseudofunctor) ((schemeStackMap a).vcomp q)).symm A C).val
    let k := squareZeroEtaleCoefficientMap hj hi w
    let qi := (DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (dmEtaleCotangentComplex (schemeStackMap i) (D(T)) (D(T'))) ≫
      (cotangentSquareZeroQuotientTruncation (Morph i).structureMap
        (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom
    let si := ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by decide)).hom.app
      (comparisonIdeal i)
    let sj := ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by decide)).hom.app
      (comparisonIdeal j)
    let qj := (DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (dmEtaleCotangentComplex (schemeStackMap j) (D(U)) (D(U'))) ≫
      (cotangentSquareZeroQuotientTruncation (Morph j).structureMap
        (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).hom
    F.map ((x ≫ qj) ≫ sj) ≫ ringedToposSinglePullbackComparison (Morph a) (-1) (comparisonIdeal j) ≫
        (DerivedCategory.singleFunctor _ (-1)).map k =
      z ≫ (y ≫ qi) ≫ si := by
  intro F x y z k qi si sj qj
  have eq : F.map x ≫ ringedToposCotangentBaseChange (Morph j) (Morph i) (Morph b) (Morph a)
      (squareZeroSchemeEtaleSquare_exists w).choose = z ≫ y :=
    affineObstruction_scheme_paste w hS e d γ hw hg A B C E
  have H := conormal_projection_square hi hj w (A.cotangentObject (D(U)) hS) x
  dsimp only at H
  rw [H, Category.assoc _ qi, ← Category.assoc (F.map x), eq, Category.assoc, Category.assoc y]

end HodgeAtoms.Stack
