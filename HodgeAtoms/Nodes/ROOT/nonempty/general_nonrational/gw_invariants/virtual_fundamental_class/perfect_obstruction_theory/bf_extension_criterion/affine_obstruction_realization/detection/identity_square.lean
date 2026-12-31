module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.test_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.test_glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.test_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.square_transport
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
set_option backward.isDefEq.respectTransparency false in
/-- For a map of thickenings of one affine scheme, compare the two normalized
obstructions by evaluating both on the same identity square. -/
theorem affineObstruction_identity_square
    {U V W : Scheme.{u}} [IsAffine U] {i : U ⟶ V} {j : U ⟶ W} {b : V ⟶ W}
    (hi : IsSquareZeroThickening i) (hj : IsSquareZeroThickening j)
    (w : 𝟙 U ≫ j = i ≫ b)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (g : comparisonIdeal j ⟶ comparisonIdeal i)
    (hg : (modulePullback _ _ (Morph (𝟙 U))).map g ≫
      squareZeroEtaleCoefficientMap hi hi (IsPushout.id_vert i).w.symm =
      squareZeroEtaleCoefficientMap hj hi w)
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {q : Rep(U) ⟶ S.toSchPseudofunctor} {v : Rep(W) ⟶ S.toSchPseudofunctor}
    {t : Rep(V) ⟶ S.toSchPseudofunctor}
    (e : @Iso (Rep(U) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(U)) S.toSchPseudofunctor) ((schemeStackMap j).vcomp v) q) (e₀ : @Iso (Rep(U) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(U)) S.toSchPseudofunctor) ((schemeStackMap i).vcomp t) q)
    (d : @Iso (Rep(V) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(V)) S.toSchPseudofunctor) ((schemeStackMap b).vcomp v) t) (d₀ : @Iso (Rep(V) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(V)) S.toSchPseudofunctor) ((schemeStackMap (𝟙 V)).vcomp t) t)
    (hw : (schemeStackMap (𝟙 U) ≫ schemeStackMap j : Rep(U) ⟶ Rep(W)) =
      (schemeStackMap i ≫ schemeStackMap b : Rep(U) ⟶ Rep(W)))
    (hw₀ : (schemeStackMap (𝟙 U) ≫ schemeStackMap i : Rep(U) ⟶ Rep(V)) =
      (schemeStackMap i ≫ schemeStackMap (𝟙 V) : Rep(U) ⟶ Rep(V)))
    (hc : @pushoutOverlap SchPseudofunctor.{u} _ (Rep(U)) (Rep(U)) (Rep(V)) (Rep(W))
      S.toSchPseudofunctor (schemeStackMap (𝟙 U)) (schemeStackMap i) (schemeStackMap j)
      (schemeStackMap b) hw v q t e d = @pushoutOverlap SchPseudofunctor.{u} _ (Rep(U)) (Rep(U)) (Rep(V)) (Rep(V))
      S.toSchPseudofunctor (schemeStackMap (𝟙 U)) (schemeStackMap i) (schemeStackMap i)
      (schemeStackMap (𝟙 V)) hw₀ t q t e₀ d₀)
    (A : RelativeDmCotangentPresentation (X := schemeStack U) (S := S) q)
    (B : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack W) (schemeStackMap j))
    (E : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack V) (schemeStackMap i)) :
    let x := (dmDerivedPullbackIdentityIso (schemeStack U) (D(U))).inv.app
      (A.cotangentObject (D(U)) hS) ≫
      (RelativeDmCotangentDescent (D(U)) (D(U)) hS (D(W)).isAlgebraicStack q
        (schemeStackMap j) (𝟙 (Rep(U))) v (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ e.symm) A B).val ≫
      (schemeCotangentPresentationIso j B).inv
    let y := (dmDerivedPullbackIdentityIso (schemeStack U) (D(U))).inv.app
      (A.cotangentObject (D(U)) hS) ≫
      (RelativeDmCotangentDescent (D(U)) (D(U)) hS (D(V)).isAlgebraicStack q
        (schemeStackMap i) (𝟙 (Rep(U))) t (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ e₀.symm) A E).val ≫
      (schemeCotangentPresentationIso i E).inv
    let qi := (DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (dmEtaleCotangentComplex (schemeStackMap i) (D(U)) (D(V))) ≫
      (cotangentSquareZeroQuotientTruncation (Morph i).structureMap
        (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom
    let qj := (DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (dmEtaleCotangentComplex (schemeStackMap j) (D(U)) (D(W))) ≫
      (cotangentSquareZeroQuotientTruncation (Morph j).structureMap
        (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).hom
    (x ≫ qj) ≫ ((DerivedCategory.singleFunctor _ 0).map g)⟦(1 : ℤ)⟧' = y ≫ qi := by
  intro x y qi qj
  let C : RelativeDmCotangentPresentation (X := schemeStack U) (S := S)
      ((schemeStackMap (𝟙 U)).vcomp q) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas (D(U)) hS A.base
  let γ := @pushoutOverlap SchPseudofunctor.{u} _ (Rep(U)) (Rep(U)) (Rep(V)) (Rep(V))
      S.toSchPseudofunctor (schemeStackMap (𝟙 U)) (schemeStackMap i) (schemeStackMap i)
      (schemeStackMap (𝟙 V)) hw₀ t q t e₀ d₀
  have H := affine_test_obstruction_square hi hj w hS e d γ hw hc A B C E
  have K := affine_test_obstruction_glued hi hi (IsPushout.id_vert i) hS e₀ d₀ γ hw₀ rfl A E C E
  refine affineObstruction_square_transport (Morph (𝟙 U))
    (L := A.cotangentObject (D(U)) hS) (I := comparisonIdeal j) (M := comparisonIdeal i)
    (B := comparisonIdeal i)
    (squareZeroEtaleCoefficientMap hj hi w)
    (squareZeroEtaleCoefficientMap hi hi (IsPushout.id_vert i).w.symm)
    g hg (x ≫ qj) (y ≫ qi) _ ?_ H
  intro t₀
  exact K t₀

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the identity lifting class for a fixed cotangent comparison. -/
theorem affineObstruction_realization_square
    {U V W : Scheme.{u}} [IsAffine U] {i : U ⟶ V} {j : U ⟶ W} {b : V ⟶ W}
    (hi : IsSquareZeroThickening i) (hj : IsSquareZeroThickening j)
    (w : 𝟙 U ≫ j = i ≫ b)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (g : comparisonIdeal j ⟶ comparisonIdeal i)
    (hg : (modulePullback _ _ (Morph (𝟙 U))).map g ≫
      squareZeroEtaleCoefficientMap hi hi (IsPushout.id_vert i).w.symm =
      squareZeroEtaleCoefficientMap hj hi w)
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {q : Rep(U) ⟶ S.toSchPseudofunctor} {v : Rep(W) ⟶ S.toSchPseudofunctor}
    {t : Rep(V) ⟶ S.toSchPseudofunctor}
    (e : @Iso (Rep(U) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(U)) S.toSchPseudofunctor) ((schemeStackMap j).vcomp v) q) (e₀ : @Iso (Rep(U) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(U)) S.toSchPseudofunctor) ((schemeStackMap i).vcomp t) q)
    (d : @Iso (Rep(V) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(V)) S.toSchPseudofunctor) ((schemeStackMap b).vcomp v) t) (d₀ : @Iso (Rep(V) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(V)) S.toSchPseudofunctor) ((schemeStackMap (𝟙 V)).vcomp t) t)
    (hw : (schemeStackMap (𝟙 U) ≫ schemeStackMap j : Rep(U) ⟶ Rep(W)) =
      (schemeStackMap i ≫ schemeStackMap b : Rep(U) ⟶ Rep(W)))
    (hw₀ : (schemeStackMap (𝟙 U) ≫ schemeStackMap i : Rep(U) ⟶ Rep(V)) =
      (schemeStackMap i ≫ schemeStackMap (𝟙 V) : Rep(U) ⟶ Rep(V)))
    (hc : @pushoutOverlap SchPseudofunctor.{u} _ (Rep(U)) (Rep(U)) (Rep(V)) (Rep(W))
      S.toSchPseudofunctor (schemeStackMap (𝟙 U)) (schemeStackMap i) (schemeStackMap j)
      (schemeStackMap b) hw v q t e d = @pushoutOverlap SchPseudofunctor.{u} _ (Rep(U)) (Rep(U)) (Rep(V)) (Rep(V))
      S.toSchPseudofunctor (schemeStackMap (𝟙 U)) (schemeStackMap i) (schemeStackMap i)
      (schemeStackMap (𝟙 V)) hw₀ t q t e₀ d₀)
    (A : RelativeDmCotangentPresentation (X := schemeStack U) (S := S) q)
    (B : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack W) (schemeStackMap j))
    (E : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack V) (schemeStackMap i))
    (C : RelativeDmCotangentPresentation (X := schemeStack U) (S := S) ((𝟙 (Rep(U))) ≫ q))
    (uA : A.cotangentObject (D(U)) hS ≅
      (squareZeroTestCotangentPullback (D(U)).isAlgebraicStack hS q (𝟙 (Rep(U))) A C).1)
    (huA : uA.hom ≫ (squareZeroTestCotangentPullback (D(U)).isAlgebraicStack hS q
        (𝟙 (Rep(U))) A C).2 =
      (dmDerivedPullbackIdentityIso (schemeStack U) (D(U))).inv.app
        (A.cotangentObject (D(U)) hS) ≫
      (RelativeDmCotangentDescent (D(U)) (D(U)) hS hS q ((𝟙 (Rep(U))) ≫ q)
        (𝟙 (Rep(U))) (𝟙 S.toSchPseudofunctor)
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) ((𝟙 (Rep(U))) ≫ q)).symm A C).val) :
    (uA.hom ≫ squareZeroObstructionClass (D(U)).isAlgebraicStack hS j hj q (𝟙 (Rep(U))) v
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ e.symm) A C B) ≫
        ((DerivedCategory.singleFunctor _ 0).map g)⟦(1 : ℤ)⟧' =
    uA.hom ≫ squareZeroObstructionClass (D(U)).isAlgebraicStack hS i hi q (𝟙 (Rep(U))) t
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ e₀.symm) A C E := by
  have hj' := affine_test_obstruction_descent hj hS q v e.symm A C B uA huA
  have hi' := affine_test_obstruction_descent hi hS q t e₀.symm A C E uA huA
  dsimp only at hj' hi'
  rw [hj', hi']
  exact affineObstruction_identity_square hi hj w g hg hS e e₀ d d₀ hw hw₀ hc A B E

end HodgeAtoms.Stack
