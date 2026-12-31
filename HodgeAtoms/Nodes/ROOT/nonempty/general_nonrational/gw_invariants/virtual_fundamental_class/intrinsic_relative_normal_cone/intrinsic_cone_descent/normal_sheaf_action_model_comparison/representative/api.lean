module

import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_map_assignment

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.cancel_along

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_comparison_tie
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_comparison_tie
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_fibrewise_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.tie_clause_cancel

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
section Tie
set_option quotPrecheck false in
set_option hygiene false in
local notation "ModR" => SheafOfModules.{1} (ringCatSheaf O)
set_option quotPrecheck false in
set_option hygiene false in
local notation "AbS" => Sheaf J AddCommGrpCat.{1}
set_option quotPrecheck false in
set_option hygiene false in
local notation "Wf" => SheafOfModules.toSheaf (ringCatSheaf O)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Qmod" => DerivedCategory.Q (C := ModR)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Qab" => DerivedCategory.Q (C := AbS)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Kr" => (Functor.objPreimage Qmod AD : CochainComplex ModR ℤ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Aim" => (Functor.obj (Functor.mapDerivedCategory Wf) AD)
set_option quotPrecheck false in
set_option hygiene false in
local notation "KAb" => Functor.objPreimage Qab Aim
set_option quotPrecheck false in
set_option hygiene false in
local notation "Hz" => derivedPicardDiagram J
set_option quotPrecheck false in
set_option hygiene false in
local notation "hz" => (fun K => (by
      change (PicardStackDiagram.ofArrow J _).Transition
      exact @quotientPicardRestriction _ _ J _ _ _ : (derivedPicardDiagram J K).Transition))
set_option quotPrecheck false in
set_option hygiene false in
local notation "trA" => transportedGoodTruncationArrow (A := AbS)
      (@Preadditive.preadditiveHasZeroMorphisms _ _ (inferInstance : Abelian AbS).toPreadditive)
set_option quotPrecheck false in
set_option hygiene false in
local notation "trM" => (letI : HasZeroMorphisms ModR :=
          @Preadditive.preadditiveHasZeroMorphisms _ _ (inferInstance : Abelian ModR).toPreadditive;
          goodTruncationArrow ModR)
set_option quotPrecheck false in
set_option hygiene false in
local notation "RK" => Functor.obj (letI : Functor.PreservesZeroMorphisms Wf := inferInstance
        Functor.mapHomologicalComplex Wf (ComplexShape.up ℤ)) Kr
set_option quotPrecheck false in
set_option hygiene false in
local notation "tM" => Functor.obj (Functor.mapArrow Wf) (Functor.obj trM Kr)

/-- Specialization of pointwise cancellation to complexes of abelian sheaves. -/
theorem TieClause.cancelToComplex {C0 : Type 1} [Category.{1} C0] (J : GrothendieckTopology C0)
    [HasSheafify J AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective J AddCommGrpCat.{1}]
    [∀ U : C0, HasWeakSheafify (J.over U) (Type 1)]
    [∀ U : C0, (J.over U).WEqualsLocallyBijective (Type 1)]
    [HasDerivedCategory.{1} AbS]
    (G : PicardStackDiagram.LocalizedMaps Hz hz (Functor.obj Qab))
    (chain : ∀ {K L}, (K ⟶ L) → (Hz K).Hom (Hz L) (hz K) (hz L))
    (hG : IsDerivedPicardAssignment J trA Qab Hz hz (@G) (@chain))
    (K L : CochainComplex AbS ℤ) {A' : DerivedCategory.{1} AbS}
    (e : (Qab).obj L ≅ A') (j1 : (Qab).obj K ≅ A')
    {t b : Arrow AbS} (m : t ⟶ b)
    {D' : PicardStackDiagram C0ᵒᵖ} {hD' : D'.Transition}
    (η : D'.Hom (PicardStackDiagram.ofArrow J t) hD' (quotientPicardRestriction J t))
    {P' : Pseudofunctor (LocallyDiscrete C0ᵒᵖ) Cat}
    (w : P' ⟶ abelianQuotientStack J t.left t.right t.hom)
    (ht : TieClause J (Functor.obj trA) (@G) K L e j1 m η w)
    (he : PicardStackDiagram.IsEquivalence η)
    (heq : (trA).obj K = b) :
    ∃ (g : (PicardStackDiagram.ofArrow J t).Hom (PicardStackDiagram.ofArrow J b)
        (quotientPicardRestriction J _) (quotientPicardRestriction J _))
      (d : (PicardStackDiagram.ofArrow J b).diagram ⟶ P'),
      IsAdditiveQuotientPushforward J m g ∧ HEq d (@G K L (j1.hom ≫ e.inv)).toStrongTrans ∧
      Nonempty (map g.toStrongTrans ⋙ map d ⋙ map w ≅ 𝟭 _) := by
  exact TieClause.cancelAlong J (H := Hz) (h := hz) (Q := Functor.obj Qab) (t := t)
    (b := b) (Functor.obj trA) (@G) K L e j1 m η w ht he (hG.1 K) heq

variable {C0 : Type 1} [Category.{1} C0]
    {J : GrothendieckTopology C0} (O : Sheaf J CommRingCat.{1})
    [GrothendieckTopology.HasSheafCompose J (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify J AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective J AddCommGrpCat.{1}]
    [∀ U : C0, HasWeakSheafify (J.over U) (Type 1)]
    [∀ U : C0, (J.over U).WEqualsLocallyBijective (Type 1)]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf O))]
    [HasDerivedCategory.{1} (Sheaf J AddCommGrpCat.{1})]
    (AD : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf O)))

set_option cleanup.letToHave false in

/-- The derived tie identifies a right inverse on total categories via the
canonical truncation pushforward and the localized representative map. -/
theorem derivedTie_representative {P' : Pseudofunctor (LocallyDiscrete C0ᵒᵖ) Cat.{1, 2}}
    (w : P' ⟶ abelianQuotientStack J (tM).left (tM).right (tM).hom)
    (hw : DerivedTie O AD w) :
    ∃ (G : PicardStackDiagram.LocalizedMaps Hz hz (Functor.obj Qab))
      (chain : ∀ {K L}, (K ⟶ L) → (Hz K).Hom (Hz L) (hz K) (hz L)),
      IsDerivedPicardAssignment J trA Qab Hz hz (@G) (@chain) ∧
      let u := (goodTruncationArrow AbS).obj RK
      let j := (((Functor.mapDerivedCategoryFactors Wf).app Kr).symm ≪≫
        (Functor.mapDerivedCategory Wf).mapIso (Functor.objObjPreimageIso Qmod AD))
      let e := Functor.objObjPreimageIso Qab Aim
      ∃ (g : (PicardStackDiagram.ofArrow J tM).Hom (PicardStackDiagram.ofArrow J u)
          (quotientPicardRestriction J _) (quotientPicardRestriction J _))
        (d : (PicardStackDiagram.ofArrow J u).diagram ⟶ P'),
        IsAdditiveQuotientPushforward J (goodTruncationArrowMapIso Wf Kr).hom g ∧
        HEq d (@G RK KAb (j.hom ≫ e.inv)).toStrongTrans ∧
        Nonempty (map g.toStrongTrans ⋙ map d ⋙ map w ≅ 𝟭 _) := by
  refine Exists.elim hw fun G hh => ?_
  refine Exists.elim hh fun chain hh => ?_
  refine Exists.elim hh fun hG hh => ?_
  refine Exists.elim hh fun E h => ?_
  refine ⟨@G, @chain, hG, ?_⟩
  have hb : (trA).obj RK = (goodTruncationArrow AbS).obj RK :=
    transportedGoodTruncationArrow_obj _ _ RK
  let j := ((Functor.mapDerivedCategoryFactors Wf).app Kr).symm ≪≫
    (Functor.mapDerivedCategory Wf).mapIso (Functor.objObjPreimageIso Qmod AD)
  let j' : (Qab).obj RK ≅ Aim := j
  have ht : TieClause J (Functor.obj trA) (@G) RK KAb (Functor.objObjPreimageIso Qab Aim)
      j' (goodTruncationArrowMapIso Wf Kr).hom (E.comparison Kr) w := h
  with_reducible
    exact TieClause.cancelToComplex J (@G) (@chain) hG RK KAb
      (t := tM) (b := (goodTruncationArrow AbS).obj RK)
      (Functor.objObjPreimageIso Qab Aim) j'
      (goodTruncationArrowMapIso Wf Kr).hom (E.comparison Kr) w ht
      (E.scalar Kr).isEquivalence hb

end Tie
end HodgeAtoms.Stack
