module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.representative.api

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
theorem derivedTie_chartMap {P' : Pseudofunctor (LocallyDiscrete C0ᵒᵖ) Cat.{1, 2}}
    (w : P' ⟶ abelianQuotientStack J (tM).left (tM).right (tM).hom)
    (hw : DerivedTie O AD w) :
    ∃ (G : PicardStackDiagram.LocalizedMaps Hz hz (Functor.obj Qab))
      (chain : ∀ {K L}, (K ⟶ L) → (Hz K).Hom (Hz L) (hz K) (hz L)),
      IsDerivedPicardAssignment J trA Qab Hz hz (@G) (@chain) ∧
      let u := (goodTruncationArrow AbS).obj RK
      let j := (Functor.mapDerivedCategoryFactors Wf).symm.app Kr ≪≫
        (Functor.mapDerivedCategory Wf).mapIso (Functor.objObjPreimageIso Qmod AD) ≪≫
        (Functor.objObjPreimageIso Qab Aim).symm
      ∃ (g : (PicardStackDiagram.ofArrow J tM).Hom (PicardStackDiagram.ofArrow J u)
          (quotientPicardRestriction J _) (quotientPicardRestriction J _))
        (d : picardStackOfComplex J RK ⟶ P'),
        IsAdditiveQuotientPushforward J (goodTruncationArrowMapIso Wf Kr).hom g ∧
        HEq d (@G RK KAb j.hom).toStrongTrans ∧
        Nonempty (map g.toStrongTrans ⋙ map d ⋙ map w ≅ 𝟭 _) := by
  refine Exists.elim (derivedTie_representative O AD w hw) fun G h => ?_
  refine Exists.elim h fun chain h => ?_
  refine And.casesOn h fun hG h => ?_
  refine Exists.elim h fun g h => ?_
  refine Exists.elim h fun d h => ?_
  refine ⟨@G, @chain, hG, g, d, h.1, ?_, h.2.2⟩
  let i := (Functor.mapDerivedCategoryFactors Wf).symm.app Kr
  let j := (Functor.mapDerivedCategory Wf).mapIso (Functor.objObjPreimageIso Qmod AD)
  let k := Functor.objObjPreimageIso Qab Aim
  let Φ := fun f : (Qab).obj RK ⟶ (Qab).obj KAb => (@G RK KAb f).toStrongTrans
  have he : HEq d (Φ ((i.hom ≫ j.hom) ≫ k.inv)) := h.2.1
  exact he.trans (heq_of_eq (congrArg Φ (Category.assoc i.hom j.hom k.inv)))

end Tie
end HodgeAtoms.Stack
