module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.test_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.test_glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.test_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.square_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pair_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pair_glue

import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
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
/-- Glue two extensions with the identity overlaps and compute the two
normalized components of the resulting obstruction. -/
theorem affineObstruction_pair_data
    {U V W P : Scheme.{u}} [IsAffine U] [IsAffine V] [IsAffine W] [IsAffine P]
    {i : U ⟶ V} {j : U ⟶ W} {l : U ⟶ P} {b : V ⟶ P} {c : W ⟶ P}
    (hi : IsSquareZeroThickening i) (hj : IsSquareZeroThickening j)
    (hl : IsSquareZeroThickening l) (h : IsPushout i j b c)
    (hb : 𝟙 U ≫ l = i ≫ b) (hc : 𝟙 U ≫ l = j ≫ c)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (g : comparisonIdeal l ⟶ comparisonIdeal i) (k : comparisonIdeal l ⟶ comparisonIdeal j)
    (hg : (modulePullback _ _ (Morph (𝟙 U))).map g ≫ squareZeroEtaleCoefficientMap hi hi
        (IsPushout.id_vert i).w.symm = squareZeroEtaleCoefficientMap hl hi hb)
    (hk : (modulePullback _ _ (Morph (𝟙 U))).map k ≫ squareZeroEtaleCoefficientMap hj hj
        (IsPushout.id_vert j).w.symm = squareZeroEtaleCoefficientMap hl hj hc)
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {q : Rep(U) ⟶ S.toSchPseudofunctor} {v : Rep(V) ⟶ S.toSchPseudofunctor}
    {w : Rep(W) ⟶ S.toSchPseudofunctor}
    (ei : @Iso (Rep(U) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(U)) S.toSchPseudofunctor) ((schemeStackMap i).vcomp v) q) (ej : @Iso (Rep(U) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(U)) S.toSchPseudofunctor) ((schemeStackMap j).vcomp w) q)
    (A : RelativeDmCotangentPresentation (X := schemeStack U) (S := S) q)
    (B : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack V) (schemeStackMap i))
    (E : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack W) (schemeStackMap j))
    (F : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack P) (schemeStackMap l))
    (C : RelativeDmCotangentPresentation (X := schemeStack U) (S := S) ((𝟙 (Rep(U))) ≫ q))
    (ux : A.cotangentObject (D(U)) hS ≅
      (squareZeroTestCotangentPullback (D(U)).isAlgebraicStack hS q (𝟙 (Rep(U))) A C).1)
    (hux : ux.hom ≫ (squareZeroTestCotangentPullback (D(U)).isAlgebraicStack hS q
        (𝟙 (Rep(U))) A C).2 =
      (dmDerivedPullbackIdentityIso (schemeStack U) (D(U))).inv.app
        (A.cotangentObject (D(U)) hS) ≫
      (RelativeDmCotangentDescent (D(U)) (D(U)) hS hS q ((𝟙 (Rep(U))) ≫ q)
        (𝟙 (Rep(U))) (𝟙 S.toSchPseudofunctor)
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) ((𝟙 (Rep(U))) ≫ q)).symm A C).val)
    (uy : A.cotangentObject (D(U)) hS ≅
      (squareZeroTestCotangentPullback (D(U)).isAlgebraicStack hS q (𝟙 (Rep(U))) A C).1)
    (huy : uy.hom ≫ (squareZeroTestCotangentPullback (D(U)).isAlgebraicStack hS q
        (𝟙 (Rep(U))) A C).2 =
      (dmDerivedPullbackIdentityIso (schemeStack U) (D(U))).inv.app
        (A.cotangentObject (D(U)) hS) ≫
      (RelativeDmCotangentDescent (D(U)) (D(U)) hS hS q ((𝟙 (Rep(U))) ≫ q)
        (𝟙 (Rep(U))) (𝟙 S.toSchPseudofunctor)
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) ((𝟙 (Rep(U))) ≫ q)).symm A C).val) :
    ∃ (p : Rep(P) ⟶ S.toSchPseudofunctor) (t : @Iso (Rep(U) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(U)) S.toSchPseudofunctor) ((schemeStackMap l).vcomp p) q),
      let z : A.cotangentObject (D(U)) hS ⟶ ((DerivedCategory.singleFunctor _ 0).obj (comparisonIdeal l))⟦(1 : ℤ)⟧ := ux.hom ≫ squareZeroObstructionClass (D(U)).isAlgebraicStack hS l hl q
        (𝟙 (Rep(U))) p (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ t.symm) A C F
      (z ≫ ((DerivedCategory.singleFunctor _ 0).map g)⟦(1 : ℤ)⟧' =
        ux.hom ≫ squareZeroObstructionClass (D(U)).isAlgebraicStack hS i hi q (𝟙 (Rep(U))) v
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ ei.symm) A C B) ∧
      (z ≫ ((DerivedCategory.singleFunctor _ 0).map k)⟦(1 : ℤ)⟧' =
        uy.hom ≫ squareZeroObstructionClass (D(U)).isAlgebraicStack hS j hj q (𝟙 (Rep(U))) w
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ ej.symm) A C E) := by
  have wb := (schemeStackMap_comp_eq (𝟙 U) l).symm.trans
    ((congrArg schemeStackMap hb).trans (schemeStackMap_comp_eq i b))
  have wc := (schemeStackMap_comp_eq (𝟙 U) l).symm.trans
    ((congrArg schemeStackMap hc).trans (schemeStackMap_comp_eq j c))
  have wi := (schemeStackMap_comp_eq (𝟙 U) i).symm.trans
    ((congrArg schemeStackMap (IsPushout.id_vert i).w.symm).trans (schemeStackMap_comp_eq i (𝟙 V)))
  have wj := (schemeStackMap_comp_eq (𝟙 U) j).symm.trans
    ((congrArg schemeStackMap (IsPushout.id_vert j).w.symm).trans (schemeStackMap_comp_eq j (𝟙 W)))
  have hid (T : Scheme.{u}) : schemeStackMap (𝟙 T) =
      Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor :=
    strongTrans_eq_of_pt (P := yoneda.obj T) (fun _ _ => rfl)
  let vi : schemeStackMap (𝟙 V) ≫ v ≅ v :=
    Bicategory.whiskerRightIso (eqToIso (hid V)) v ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{u}) v
  let wj' : schemeStackMap (𝟙 W) ≫ w ≅ w :=
    Bicategory.whiskerRightIso (eqToIso (hid W)) w ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{u}) w
  let γi := @pushoutOverlap SchPseudofunctor.{u} _ (Rep(U)) (Rep(U)) (Rep(V)) (Rep(V))
    S.toSchPseudofunctor (schemeStackMap (𝟙 U)) (schemeStackMap i) (schemeStackMap i)
    (schemeStackMap (𝟙 V)) wi v q v ei vi
  let γj := @pushoutOverlap SchPseudofunctor.{u} _ (Rep(U)) (Rep(U)) (Rep(W)) (Rep(W))
    S.toSchPseudofunctor (schemeStackMap (𝟙 U)) (schemeStackMap j) (schemeStackMap j)
    (schemeStackMap (𝟙 W)) wj w q w ej wj'
  obtain ⟨p, t, db, dc, hdb, hdc⟩ := affineObstruction_pair_glue hi h wb wc S hS γi γj
  exact ⟨p, t,
    affineObstruction_pair_component hi hl hb g hg hS t ei db vi wb wi hdb A F B C ux hux ux hux,
    affineObstruction_pair_component hj hl hc k hk hS t ej dc wj' wc wj hdc A F E C ux hux uy huy⟩

end HodgeAtoms.Stack
