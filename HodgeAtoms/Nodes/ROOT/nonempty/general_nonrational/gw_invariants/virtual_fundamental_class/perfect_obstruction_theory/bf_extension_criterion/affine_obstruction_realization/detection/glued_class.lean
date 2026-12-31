module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.test_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.universal_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pushout_iso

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
  inducedEtaleRingedToposMorphism (schemeStackMap i) (schemeStack_isDeligneMumford _)
    (schemeStack_isDeligneMumford _)
set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

open scoped Bicategory Pseudofunctor.StrongTrans

local notation "D(" X ")" => schemeStack_isDeligneMumford X
local notation "Rep(" X ")" => StackInGroupoids.toSchPseudofunctor (schemeStack X)

set_option backward.isDefEq.respectTransparency false in
/-- If a degree-one class evaluates to the prescribed class of a thickening
upstairs, it is the class of its affine pushout with the induced ideal
identification. The map along which we glue need not be étale. -/
theorem affineObstruction_glued_class
    {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {a : T ⟶ U} {b : T' ⟶ U'} {j : U ⟶ U'}
    [IsAffineHom a] (hi : IsSquareZeroThickening i) (hj : IsSquareZeroThickening j)
    (h : IsPushout i a b j)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(T)))]
    [IsAffine T]
    [IsAffine U]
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
    (E : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T') (schemeStackMap i))
    (M : SheafOfModules.{u + 1} (O(U)))
    (r : (modulePullback _ _ (Morph a)).obj M ⟶ comparisonIdeal i)
    (hr : ∀ Z : SheafOfModules.{u + 1} (O(U)),
      Function.Bijective (fun g : Z ⟶ M => (modulePullback _ _ (Morph a)).map g ≫ r))
    (ξ : A.cotangentObject (D(U)) hS ⟶
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧) :
    let F := dmStackDerivedPullback (schemeStackMap a) (D(U)) (D(T))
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
    let qi := (DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (dmEtaleCotangentComplex (schemeStackMap i) (D(T)) (D(T'))) ≫
      (cotangentSquareZeroQuotientTruncation (Morph i).structureMap
        (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom
    let si := ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by decide)).hom.app
      (comparisonIdeal i)
    let sj := ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by decide)).hom.app M
    let qj := (DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (dmEtaleCotangentComplex (schemeStackMap j) (D(U)) (D(U'))) ≫
      (cotangentSquareZeroQuotientTruncation (Morph j).structureMap
        (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).hom
    F.map (ξ ≫ sj) ≫ ringedToposSinglePullbackComparison (Morph a) (-1) M ≫
        (DerivedCategory.singleFunctor _ (-1)).map r = z ≫ (y ≫ qi) ≫ si →
    ∃ u : comparisonIdeal j ≅ M,
      (x ≫ qj) ≫ ((DerivedCategory.singleFunctor _ 0).map u.hom)⟦(1 : ℤ)⟧' = ξ := by
  intro F x y z qi si sj qj he
  refine affineObstruction_universal_evaluation (Morph a) (squareZeroEtaleCoefficientMap hj hi h.w.symm) r
    (pushout_coefficient_iso hi hj h) hr (x ≫ qj) (z ≫ y ≫ qi) ξ ?_ ?_
  · intro t
    rw [Category.assoc z]
    exact affine_test_obstruction_glued hi hj h hS e d γ hw hg A B C E t
  · rw [Category.assoc z]
    exact he

end HodgeAtoms.Stack
