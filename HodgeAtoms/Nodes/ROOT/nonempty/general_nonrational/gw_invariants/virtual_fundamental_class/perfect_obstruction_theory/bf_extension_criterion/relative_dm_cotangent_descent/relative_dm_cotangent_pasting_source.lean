module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Reassoc

public section

namespace HodgeAtoms.Stack

open CategoryTheory
open scoped Bicategory

universe u

/-- The pasting equation for the source level map: the comparison cell of the
composite `rB ≫ mm` against the prescribed lift `c`, from the whiskered lift
equations of `rB`, `mm` and `c` and the defining pastes of their comparison
cells `θmm` and `θc`. -/
@[blueprint "relative_dm_cotangent_pasting_source"]
theorem relativeDmCotangent_pasting_source {B : Type (u + 2)} [Bicategory B]
    {W P T Q0 X S U1 V1 Vn : B}
    {fstP : P ⟶ U1} {sndP : P ⟶ Vn} {g1 : U1 ⟶ V1} {π' : Vn ⟶ V1}
    {fstT : T ⟶ X} {sndT : T ⟶ Vn} {f : X ⟶ S} {v : V1 ⟶ S}
    {fstQ : Q0 ⟶ X} {sndQ : Q0 ⟶ V1} {ach : U1 ⟶ Q0}
    {rB : W ⟶ P} {mm : P ⟶ T} {c : W ⟶ T}
    {isoP : fstP ≫ g1 ≅ sndP ≫ π'} {isoT : fstT ≫ f ≅ sndT ≫ (π' ≫ v)}
    {isoQ : fstQ ≫ f ≅ sndQ ≫ v}
    {β : W ⟶ U1} {δ : W ⟶ Vn} {cellB : δ ≫ π' ≅ β ≫ g1}
    {er1 : rB ≫ fstP ≅ β} {er2 : rB ≫ sndP ≅ δ} {hg2 : ach ≫ sndQ ≅ g1}
    {mmF : mm ≫ fstT ≅ fstP ≫ ach ≫ fstQ} {mmS : mm ≫ sndT ≅ sndP}
    {cF : c ≫ fstT ≅ β ≫ ach ≫ fstQ} {cS : c ≫ sndT ≅ δ}
    {ecfst : c ≫ fstT ≅ (rB ≫ mm) ≫ fstT} {ecsnd : c ≫ sndT ≅ (rB ≫ mm) ≫ sndT}
    {θmm : (fstP ≫ ach ≫ fstQ) ≫ f ≅ sndP ≫ (π' ≫ v)}
    {θc : (β ≫ ach ≫ fstQ) ≫ f ≅ δ ≫ (π' ≫ v)}
    (hzW : rB ◁ isoP.hom = (α_ rB fstP g1).inv ≫ er1.hom ▷ g1 ≫ cellB.inv ≫
      er2.inv ▷ π' ≫ (α_ rB sndP π').hom)
    (hmW : mm ◁ isoT.hom = (α_ mm fstT f).inv ≫ mmF.hom ▷ f ≫ θmm.hom ≫
      mmS.inv ▷ (π' ≫ v) ≫ (α_ mm sndT (π' ≫ v)).hom)
    (hcW : c ◁ isoT.hom = (α_ c fstT f).inv ≫ cF.hom ▷ f ≫ θc.hom ≫
      cS.inv ▷ (π' ≫ v) ≫ (α_ c sndT (π' ≫ v)).hom)
    (hecfst : ecfst = cF ≪≫ (((α_ rB mm fstT) ≪≫ Bicategory.whiskerLeftIso rB mmF ≪≫
      (α_ rB fstP (ach ≫ fstQ)).symm ≪≫ Bicategory.whiskerRightIso er1 (ach ≫ fstQ)).symm))
    (hecSnd : ecsnd = cS ≪≫ (((α_ rB mm sndT) ≪≫ Bicategory.whiskerLeftIso rB mmS ≪≫
      er2).symm))
    (hθmm : θmm = (α_ fstP (ach ≫ fstQ) f) ≪≫
      Bicategory.whiskerLeftIso fstP
        ((α_ ach fstQ f) ≪≫ Bicategory.whiskerLeftIso ach isoQ) ≪≫
      Bicategory.whiskerLeftIso fstP (α_ ach sndQ v).symm ≪≫
      Bicategory.whiskerLeftIso fstP (Bicategory.whiskerRightIso hg2 v) ≪≫
      (α_ fstP g1 v).symm ≪≫ Bicategory.whiskerRightIso isoP v ≪≫ (α_ sndP π' v))
    (hθc : θc = (α_ β (ach ≫ fstQ) f) ≪≫
      Bicategory.whiskerLeftIso β
        ((α_ ach fstQ f) ≪≫ Bicategory.whiskerLeftIso ach isoQ ≪≫
          (α_ ach sndQ v).symm) ≪≫
      Bicategory.whiskerLeftIso β (Bicategory.whiskerRightIso hg2 v) ≪≫
      (α_ β g1 v).symm ≪≫ Bicategory.whiskerRightIso cellB.symm v ≪≫
      (α_ δ π' v)) :
    (ecfst.hom ▷ f) ≫ (α_ (rB ≫ mm) fstT f).hom ≫ (rB ≫ mm) ◁ isoT.hom ≫
        (α_ (rB ≫ mm) sndT (π' ≫ v)).inv =
      (α_ c fstT f).hom ≫ c ◁ isoT.hom ≫ (α_ c sndT (π' ≫ v)).inv ≫
        (ecsnd.hom ▷ (π' ≫ v)) := by
  have hexch : ∀ {a b c d : B} (fmap : a ⟶ b) {gmap g'map : b ⟶ c}
      (η : gmap ⟶ g'map) (hmap : c ⟶ d),
      fmap ◁ (η ▷ hmap) = (α_ fmap gmap hmap).inv ≫ (fmap ◁ η) ▷ hmap ≫
        (α_ fmap g'map hmap).hom := by
    intro a b c d fmap gmap g'map η hmap
    have hnat := Bicategory.associator_naturality_middle fmap η hmap
    calc fmap ◁ (η ▷ hmap)
        = (α_ fmap gmap hmap).inv ≫ ((fmap ◁ η) ▷ hmap ≫
            (α_ fmap g'map hmap).hom) := by
          rw [hnat]; simp [Category.assoc]
      _ = (α_ fmap gmap hmap).inv ≫ (fmap ◁ η) ▷ hmap ≫
            (α_ fmap g'map hmap).hom := by
          simp only [Category.assoc]
  rw [hecfst, hecSnd, hcW]
  simp only [Bicategory.comp_whiskerLeft]
  rw [hmW, hθmm]
  simp only [Bicategory.whiskerLeft_comp, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv]
  simp only [hexch]
  rw [hzW, hθc]
  simp only [Bicategory.whiskerLeft_comp, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv]
  simp only [Bicategory.associator_naturality_left,
    Bicategory.associator_naturality_middle, Bicategory.associator_naturality_right,
    Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id, Category.id_comp, Category.comp_id]
  simp only [Bicategory.associator_naturality_left_assoc,
    Bicategory.associator_naturality_middle_assoc,
    Bicategory.associator_naturality_right_assoc,
    Bicategory.associator_inv_naturality_left_assoc,
    Bicategory.associator_inv_naturality_middle_assoc,
    Bicategory.associator_inv_naturality_right_assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Iso.hom_inv_id,
    Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
    Bicategory.whisker_exchange, Bicategory.whisker_exchange_assoc,
    Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv,
    Bicategory.whiskerRightIso_inv, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Category.id_comp, Category.comp_id, Bicategory.whiskerLeft_id,
    Bicategory.id_whiskerRight, Bicategory.whiskerRight_id, Bicategory.id_whiskerLeft]
  have h123 : (α_ β ach fstQ).inv ▷ f ≫ er1.inv ▷ ach ▷ fstQ ▷ f ≫
        (α_ (rB ≫ fstP) ach fstQ).hom ▷ f =
      (α_ β (ach ≫ fstQ) f).hom ≫ er1.inv ▷ ((ach ≫ fstQ) ≫ f) ≫
        (α_ (rB ≫ fstP) (ach ≫ fstQ) f).inv := by
    have hii := Bicategory.associator_naturality_left er1.inv (ach ≫ fstQ) f
    have hiii := Bicategory.associator_naturality_left er1.inv ach fstQ
    have hiii' := congrArg (· ▷ f) hiii
    simp only [Bicategory.comp_whiskerRight] at hiii'
    have hii2 : (er1.inv ▷ (ach ≫ fstQ)) ▷ f =
        (α_ β (ach ≫ fstQ) f).hom ≫ er1.inv ▷ ((ach ≫ fstQ) ≫ f) ≫
          (α_ (rB ≫ fstP) (ach ≫ fstQ) f).inv := by
      calc (er1.inv ▷ (ach ≫ fstQ)) ▷ f
          = ((α_ β (ach ≫ fstQ) f).hom ≫ er1.inv ▷ ((ach ≫ fstQ) ≫ f)) ≫
              (α_ (rB ≫ fstP) (ach ≫ fstQ) f).inv := by
            rw [← hii]
            simp [Category.assoc]
        _ = (α_ β (ach ≫ fstQ) f).hom ≫ er1.inv ▷ ((ach ≫ fstQ) ≫ f) ≫
              (α_ (rB ≫ fstP) (ach ≫ fstQ) f).inv := by
            rw [Category.assoc]
    calc (α_ β ach fstQ).inv ▷ f ≫ er1.inv ▷ ach ▷ fstQ ▷ f ≫
          (α_ (rB ≫ fstP) ach fstQ).hom ▷ f
        = (er1.inv ▷ (ach ≫ fstQ)) ▷ f := by
          rw [hiii', ← Category.assoc ((α_ β ach fstQ).inv ▷ f)
            ((α_ β ach fstQ).hom ▷ f) ((er1.inv ▷ (ach ≫ fstQ)) ▷ f),
            ← Bicategory.comp_whiskerRight, Iso.inv_hom_id,
            Bicategory.id_whiskerRight, Category.id_comp]
      _ = (α_ β (ach ≫ fstQ) f).hom ≫ er1.inv ▷ ((ach ≫ fstQ) ≫ f) ≫
            (α_ (rB ≫ fstP) (ach ≫ fstQ) f).inv := hii2
  have hmid : er1.inv ▷ ((ach ≫ fstQ) ≫ f) ≫ (α_ rB fstP ((ach ≫ fstQ) ≫ f)).hom ≫
        rB ◁ fstP ◁ (α_ ach fstQ f).hom ≫ rB ◁ fstP ◁ ach ◁ isoQ.hom ≫
        rB ◁ fstP ◁ (α_ ach sndQ v).inv ≫ rB ◁ fstP ◁ hg2.hom ▷ v ≫
        (α_ rB fstP (g1 ≫ v)).inv =
      β ◁ ((α_ ach fstQ f).hom ≫ ach ◁ isoQ.hom ≫ (α_ ach sndQ v).inv ≫ hg2.hom ▷ v) ≫
        er1.inv ▷ (g1 ≫ v) := by
    have hnatR := Bicategory.associator_naturality_right rB fstP
      ((α_ ach fstQ f).hom ≫ ach ◁ isoQ.hom ≫ (α_ ach sndQ v).inv ≫ hg2.hom ▷ v)
    have hex := Bicategory.whisker_exchange er1.inv
      ((α_ ach fstQ f).hom ≫ ach ◁ isoQ.hom ≫ (α_ ach sndQ v).inv ≫ hg2.hom ▷ v)
    calc er1.inv ▷ ((ach ≫ fstQ) ≫ f) ≫ (α_ rB fstP ((ach ≫ fstQ) ≫ f)).hom ≫
          rB ◁ fstP ◁ (α_ ach fstQ f).hom ≫ rB ◁ fstP ◁ ach ◁ isoQ.hom ≫
          rB ◁ fstP ◁ (α_ ach sndQ v).inv ≫ rB ◁ fstP ◁ hg2.hom ▷ v ≫
          (α_ rB fstP (g1 ≫ v)).inv
        = er1.inv ▷ ((ach ≫ fstQ) ≫ f) ≫ (α_ rB fstP ((ach ≫ fstQ) ≫ f)).hom ≫
            (rB ◁ fstP ◁ ((α_ ach fstQ f).hom ≫ ach ◁ isoQ.hom ≫
              (α_ ach sndQ v).inv ≫ hg2.hom ▷ v)) ≫ (α_ rB fstP (g1 ≫ v)).inv := by
          simp only [Bicategory.whiskerLeft_comp, Category.assoc]
      _ = er1.inv ▷ ((ach ≫ fstQ) ≫ f) ≫ ((rB ≫ fstP) ◁
            ((α_ ach fstQ f).hom ≫ ach ◁ isoQ.hom ≫ (α_ ach sndQ v).inv ≫ hg2.hom ▷ v)) ≫
            (α_ rB fstP (g1 ≫ v)).hom ≫ (α_ rB fstP (g1 ≫ v)).inv := by
          simp only [← Bicategory.associator_naturality_right_assoc]
      _ = er1.inv ▷ ((ach ≫ fstQ) ≫ f) ≫ ((rB ≫ fstP) ◁
            ((α_ ach fstQ f).hom ≫ ach ◁ isoQ.hom ≫ (α_ ach sndQ v).inv ≫ hg2.hom ▷ v)) := by
          simp [Category.assoc]
      _ = β ◁ ((α_ ach fstQ f).hom ≫ ach ◁ isoQ.hom ≫ (α_ ach sndQ v).inv ≫ hg2.hom ▷ v) ≫
            er1.inv ▷ (g1 ≫ v) := hex.symm
  have hcancel : (er1.inv ▷ (g1 ≫ v)) ≫ (α_ (rB ≫ fstP) g1 v).inv ≫
        (er1.hom ▷ g1 ▷ v) =
      (α_ β g1 v).inv := by
    have hnat := Bicategory.associator_naturality_left er1.hom g1 v
    have hmid2 : (α_ (rB ≫ fstP) g1 v).inv ≫ (er1.hom ▷ g1 ▷ v) =
        (er1.hom ▷ (g1 ≫ v)) ≫ (α_ β g1 v).inv := by
      calc (α_ (rB ≫ fstP) g1 v).inv ≫ (er1.hom ▷ g1 ▷ v)
          = ((α_ (rB ≫ fstP) g1 v).inv ≫ ((er1.hom ▷ g1 ▷ v) ≫ (α_ β g1 v).hom)) ≫
              (α_ β g1 v).inv := by
            simp [Category.assoc]
        _ = ((α_ (rB ≫ fstP) g1 v).inv ≫ (α_ (rB ≫ fstP) g1 v).hom) ≫
              (er1.hom ▷ (g1 ≫ v)) ≫ (α_ β g1 v).inv := by
            rw [hnat]
            simp only [Category.assoc]
        _ = (er1.hom ▷ (g1 ≫ v)) ≫ (α_ β g1 v).inv := by
            simp [Category.assoc]
    calc (er1.inv ▷ (g1 ≫ v)) ≫ (α_ (rB ≫ fstP) g1 v).inv ≫ (er1.hom ▷ g1 ▷ v)
        = ((er1.inv ≫ er1.hom) ▷ (g1 ≫ v)) ≫ (α_ β g1 v).inv := by
          rw [hmid2, ← Category.assoc (er1.inv ▷ (g1 ≫ v)) (er1.hom ▷ (g1 ≫ v))
            (α_ β g1 v).inv, ← Bicategory.comp_whiskerRight]
      _ = (α_ β g1 v).inv := by
          simp only [Iso.inv_hom_id, Bicategory.id_whiskerRight, Category.id_comp]
  bicategory
  simp only [Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_inv,
    Bicategory.whiskerRightIso_inv, Category.id_comp, Category.comp_id]
  simp
  have h123' := reassoc_of% h123
  have hmid' := reassoc_of% hmid
  have hcancel' := reassoc_of% hcancel
  rw [h123']
  simp only [Iso.inv_hom_id_assoc, Category.id_comp]
  rw [hmid', hcancel']
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]

end HodgeAtoms.Stack
