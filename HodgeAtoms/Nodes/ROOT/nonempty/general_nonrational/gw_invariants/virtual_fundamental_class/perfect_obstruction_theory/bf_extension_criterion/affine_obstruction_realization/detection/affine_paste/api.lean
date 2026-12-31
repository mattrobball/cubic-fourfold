module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.affine_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeCotangentPresentationIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeCotangentPresentationIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.scheme_descent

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
/-- Compatibility with the ringed-topos comparison for the square of schemes. -/
theorem affineObstruction_scheme_paste
    {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {a : T ⟶ U} {b : T' ⟶ U'} {j : U ⟶ U'}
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
    F.map x ≫ ringedToposCotangentBaseChange (Morph j) (Morph i) (Morph b) (Morph a)
      (squareZeroSchemeEtaleSquare_exists w).choose = z ≫ y := by
  intro F x y z
  have H := affineObstruction_paste (D(U)) (D(T)) (D(U')).isAlgebraicStack
    (D(T')).isAlgebraicStack hS (f := schemeStackMap a) (i := schemeStackMap i)
    (j := schemeStackMap j) (b := schemeStackMap b) (q := q) (t := t) (v := v)
    hw e d γ hg A B C E
  dsimp only at H
  have K := scheme_square_cotangent_descent w B E
  dsimp only at K
  dsimp only [x, y, schemeCotangentPresentationIso]
  let m := dmCotangentPresentationIso (D(U)) (D(U')) (schemeStackMap j) B
  rw [← K, ← Category.assoc _ _ m.inv, ← F.map_comp_assoc,
    Category.assoc _ m.inv m.hom, m.inv_hom_id, Category.comp_id,
    ← Category.assoc (F.map _), H, Category.assoc, Category.assoc]
  rfl

end HodgeAtoms.Stack
