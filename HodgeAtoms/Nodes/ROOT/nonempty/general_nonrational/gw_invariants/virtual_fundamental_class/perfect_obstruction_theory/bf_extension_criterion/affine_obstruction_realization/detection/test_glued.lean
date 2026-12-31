module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.ringed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.affine_paste.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pushout_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le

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
/-- A candidate conormal class for a glued square is the obstruction precisely
when its evaluation is the obstruction for the original square. -/
theorem affine_test_obstruction_glued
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
    (ξ : A.cotangentObject (D(U)) hS ⟶
      ((DerivedCategory.singleFunctor _ 0).obj (comparisonIdeal j))⟦(1 : ℤ)⟧) :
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
    let k := squareZeroEtaleCoefficientMap hj hi h.w.symm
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
    ξ = x ≫ qj ↔
      F.map (ξ ≫ sj) ≫ ringedToposSinglePullbackComparison (Morph a) (-1) (comparisonIdeal j) ≫
        (DerivedCategory.singleFunctor _ (-1)).map k =
      z ≫ (y ≫ qi) ≫ si := by
  intro F x y z k qi si sj qj
  have := relativeDmCotangent_isLE A (D(U)) hS
  have eq : F.map x ≫ ringedToposCotangentBaseChange (Morph j) (Morph i) (Morph b) (Morph a)
      (squareZeroSchemeEtaleSquare_exists h.w.symm).choose = z ≫ y :=
    affineObstruction_scheme_paste h.w.symm hS e d γ hw hg A B C E
  refine (pushout_conormal_projection_iff hi hj h (A.cotangentObject (D(U)) hS) x ξ).trans ?_
  rw [Category.assoc y, ← Category.assoc z, ← eq, Category.assoc (F.map x)]
  exact Iff.rfl

end HodgeAtoms.Stack
