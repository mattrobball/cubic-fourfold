module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_pasting_geometry_public.TwoFibreProductBaseChangeCoherence
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public noncomputable section

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

universe v w v₁ u

namespace HodgeAtoms.Stack

section BicategoryPasting

variable {B : Type*} [Bicategory B]
variable {F G H J P Q V : B}
variable {f : F ⟶ G} {g : H ⟶ G} {h : J ⟶ H}
variable {p : P ⟶ F} {q : P ⟶ H}
variable {pQ : Q ⟶ P} {qQ : Q ⟶ J}
variable {pV : V ⟶ F} {qV : V ⟶ J}
variable {isoFG : p ≫ f ≅ q ≫ g} {isoQH : pQ ≫ q ≅ qQ ≫ h} {isoFHG : pV ≫ f ≅ qV ≫ (h ≫ g)}
variable {hom : Q ⟶ V} {inv₁ : V ⟶ P} {inv : V ⟶ Q}
variable {firstProj : hom ≫ pV ≅ pQ ≫ p} {secondProj : hom ≫ qV ≅ qQ}
variable {inv₁_fst : inv₁ ≫ p ≅ pV} {inv₁_snd : inv₁ ≫ q ≅ qV ≫ h}
variable {inv_fst : inv ≫ pQ ≅ inv₁} {inv_snd : inv ≫ qQ ≅ qV}

private lemma whiskerLeft_iso_conj {X Y Z : B} {a b : X ⟶ Y} (e : a ≅ b) {u v : Y ⟶ Z} (α : u ⟶ v) :
    a ◁ α = (e.hom ▷ u) ≫ b ◁ α ≫ (e.inv ▷ v) := by
  rw [← Bicategory.whisker_exchange_assoc, ← Bicategory.comp_whiskerRight, e.hom_inv_id,
    Bicategory.id_whiskerRight, Category.comp_id]

private lemma pasting_unit_pQ_w
    (h1 : hom ◁ isoFHG.hom =
      (α_ hom pV f).inv ≫ firstProj.hom ▷ f ≫
        ((α_ pQ p f).hom ≫ pQ ◁ isoFG.hom ≫ (α_ pQ q g).inv ≫ isoQH.hom ▷ g ≫ (α_ qQ h g).hom) ≫
        secondProj.inv ▷ (h ≫ g) ≫ (α_ hom qV (h ≫ g)).hom)
    (h2 : inv₁ ◁ isoFG.hom =
      (α_ inv₁ p f).inv ≫ inv₁_fst.hom ▷ f ≫ (isoFHG.hom ≫ (α_ qV h g).inv) ≫
        inv₁_snd.inv ▷ g ≫ (α_ inv₁ q g).hom) :
    let unit_pQ_p : (𝟙 Q ≫ pQ) ≫ p ≅ ((hom ≫ inv) ≫ pQ) ≫ p :=
      Bicategory.whiskerRightIso (λ_ pQ) p ≪≫ firstProj.symm ≪≫
        Bicategory.whiskerLeftIso hom inv₁_fst.symm ≪≫ (α_ hom inv₁ p).symm ≪≫
        Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso hom inv_fst.symm ≪≫ (α_ hom inv pQ).symm) p
    let unit_pQ_q : (𝟙 Q ≫ pQ) ≫ q ≅ ((hom ≫ inv) ≫ pQ) ≫ q :=
      Bicategory.whiskerRightIso (λ_ pQ) q ≪≫ isoQH ≪≫
        Bicategory.whiskerRightIso secondProj.symm h ≪≫ (α_ hom qV h) ≪≫
        Bicategory.whiskerLeftIso hom inv₁_snd.symm ≪≫ (α_ hom inv₁ q).symm ≪≫
        Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso hom inv_fst.symm ≪≫ (α_ hom inv pQ).symm) q
    unit_pQ_p.hom ▷ f ≫ (α_ ((hom ≫ inv) ≫ pQ) p f).hom ≫
        ((hom ≫ inv) ≫ pQ) ◁ isoFG.hom ≫ (α_ ((hom ≫ inv) ≫ pQ) q g).inv =
      (α_ (𝟙 Q ≫ pQ) p f).hom ≫ (𝟙 Q ≫ pQ) ◁ isoFG.hom ≫
        (α_ (𝟙 Q ≫ pQ) q g).inv ≫ unit_pQ_q.hom ▷ g := by
  intro unit_pQ_p unit_pQ_q
  let e : (hom ≫ inv) ≫ pQ ≅ hom ≫ inv₁ := (α_ hom inv pQ) ≪≫ Bicategory.whiskerLeftIso hom inv_fst
  have hinv_iso : ((hom ≫ inv) ≫ pQ) ◁ isoFG.hom =
      e.hom ▷ (p ≫ f) ≫ (α_ hom inv₁ (p ≫ f)).hom ≫ hom ◁ (inv₁ ◁ isoFG.hom) ≫
        (α_ hom inv₁ (q ≫ g)).inv ≫ e.inv ▷ (q ≫ g) := by
    rw [whiskerLeft_iso_conj e isoFG.hom]
    simp [Category.assoc]
  rw [hinv_iso, h2]
  simp only [unit_pQ_p, unit_pQ_q, e, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerLeftIso_inv,
    Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc]
  have hc1 : (hom ◁ inv_fst.inv) ▷ p ▷ f ≫ (α_ hom inv pQ).inv ▷ p ▷ f ≫
      (α_ ((hom ≫ inv) ≫ pQ) p f).hom ≫
      (α_ hom inv pQ).hom ▷ (p ≫ f) ≫ (hom ◁ inv_fst.hom) ▷ (p ≫ f) ≫
      (α_ hom inv₁ (p ≫ f)).hom ≫ hom ◁ (α_ inv₁ p f).inv =
      (α_ hom inv₁ p).hom ▷ f ≫ (α_ hom (inv₁ ≫ p) f).hom := by
    have hnat : (α_ hom inv pQ).hom ▷ (p ≫ f) ≫ (hom ◁ inv_fst.hom) ▷ (p ≫ f) =
        (α_ ((hom ≫ inv) ≫ pQ) p f).inv ≫
          ((α_ hom inv pQ).hom ▷ p ▷ f ≫ (hom ◁ inv_fst.hom) ▷ p ▷ f) ≫
          (α_ (hom ≫ inv₁) p f).hom := by
      bicategory
    rw [reassoc_of% hnat, Iso.hom_inv_id_assoc]
    have hcan : (hom ◁ inv_fst.inv) ▷ p ▷ f ≫ (α_ hom inv pQ).inv ▷ p ▷ f ≫
        (α_ hom inv pQ).hom ▷ p ▷ f ≫ (hom ◁ inv_fst.hom) ▷ p ▷ f = 𝟙 _ := by
      simp only [← Bicategory.comp_whiskerRight, Iso.inv_hom_id_assoc,
        ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
        Bicategory.id_whiskerRight]
    rw [reassoc_of% hcan]
    bicategory
  rw [reassoc_of% hc1]
  have hc2 : (hom ◁ inv₁_fst.inv) ▷ f ≫ (α_ hom inv₁ p).inv ▷ f ≫
      (α_ hom inv₁ p).hom ▷ f ≫ (α_ hom (inv₁ ≫ p) f).hom ≫ hom ◁ inv₁_fst.hom ▷ f =
      (α_ hom pV f).hom := by
    have hnat : (α_ hom (inv₁ ≫ p) f).hom ≫ hom ◁ inv₁_fst.hom ▷ f =
        (hom ◁ inv₁_fst.hom) ▷ f ≫ (α_ hom pV f).hom := by bicategory
    rw [hnat]
    simp only [← Bicategory.comp_whiskerRight_assoc, Iso.inv_hom_id_assoc,
      ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
      Bicategory.id_whiskerRight, Category.id_comp]
  rw [reassoc_of% hc2, h1]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Bicategory.inv_hom_whiskerRight_assoc]
  have hL : (λ_ pQ).hom ▷ p ▷ f ≫ (α_ pQ p f).hom ≫ pQ ◁ isoFG.hom =
      (α_ (𝟙 Q ≫ pQ) p f).hom ≫ (𝟙 Q ≫ pQ) ◁ isoFG.hom ≫
        (α_ (𝟙 Q ≫ pQ) q g).inv ≫ (λ_ pQ).hom ▷ q ▷ g ≫ (α_ pQ q g).hom := by
    rw [whiskerLeft_iso_conj (λ_ pQ) isoFG.hom]
    simp only [Category.assoc]
    bicategory
  rw [reassoc_of% hL, Iso.hom_inv_id_assoc]
  have hR : hom ◁ inv₁_snd.inv ▷ g ≫ hom ◁ (α_ inv₁ q g).hom ≫
      (α_ hom inv₁ (q ≫ g)).inv ≫ (hom ◁ inv_fst.inv) ▷ (q ≫ g) ≫
      (α_ hom inv pQ).inv ▷ (q ≫ g) ≫ (α_ ((hom ≫ inv) ≫ pQ) q g).inv =
      (α_ hom (qV ≫ h) g).inv ≫ (hom ◁ inv₁_snd.inv) ▷ g ≫ (α_ hom inv₁ q).inv ▷ g ≫
        (hom ◁ inv_fst.inv) ▷ q ▷ g ≫ (α_ hom inv pQ).inv ▷ q ▷ g := by
    have hnat : (hom ◁ inv_fst.inv) ▷ (q ≫ g) ≫ (α_ hom inv pQ).inv ▷ (q ≫ g) =
        (α_ (hom ≫ inv₁) q g).inv ≫
          ((hom ◁ inv_fst.inv) ▷ q ▷ g ≫ (α_ hom inv pQ).inv ▷ q ▷ g) ≫
          (α_ ((hom ≫ inv) ≫ pQ) q g).hom := by
      bicategory
    rw [reassoc_of% hnat, Iso.hom_inv_id, Category.comp_id]
    bicategory
  rw [hR]
  bicategory

private lemma pasting_unit_w
    (h3 : inv ◁ isoQH.hom =
      (α_ inv pQ q).inv ≫ inv_fst.hom ▷ q ≫ inv₁_snd.hom ≫ inv_snd.inv ▷ h ≫ (α_ inv qQ h).hom)
    (unit_pQ : 𝟙 Q ≫ pQ ≅ (hom ≫ inv) ≫ pQ)
    (hunit_pQ_q : unit_pQ.hom ▷ q =
      ((λ_ pQ).hom ▷ q) ≫ isoQH.hom ≫ (secondProj.inv ▷ h) ≫ (α_ hom qV h).hom ≫
        (hom ◁ inv₁_snd.inv) ≫ (α_ hom inv₁ q).inv ≫
        ((hom ◁ inv_fst.inv ≫ (α_ hom inv pQ).inv) ▷ q)) :
    let unit_qQ : 𝟙 Q ≫ qQ ≅ (hom ≫ inv) ≫ qQ :=
      λ_ qQ ≪≫ secondProj.symm ≪≫ Bicategory.whiskerLeftIso hom inv_snd.symm ≪≫ (α_ hom inv qQ).symm
    unit_pQ.hom ▷ q ≫ (α_ (hom ≫ inv) pQ q).hom ≫ (hom ≫ inv) ◁ isoQH.hom ≫
        (α_ (hom ≫ inv) qQ h).inv =
      (α_ (𝟙 Q) pQ q).hom ≫ (𝟙 Q) ◁ isoQH.hom ≫ (α_ (𝟙 Q) qQ h).inv ≫ unit_qQ.hom ▷ h := by
  intro unit_qQ
  rw [hunit_pQ_q]
  have hcomp : (hom ≫ inv) ◁ isoQH.hom =
      (α_ hom inv (pQ ≫ q)).hom ≫ hom ◁ (inv ◁ isoQH.hom) ≫ (α_ hom inv (qQ ≫ h)).inv := by
    simp
  rw [hcomp, h3]
  simp only [unit_qQ, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight,
    Category.assoc]
  have h1' : (hom ◁ inv_fst.inv) ▷ q ≫ (α_ hom inv pQ).inv ▷ q ≫
      (α_ (hom ≫ inv) pQ q).hom ≫ (α_ hom inv (pQ ≫ q)).hom ≫ hom ◁ (α_ inv pQ q).inv ≫
      hom ◁ (inv_fst.hom ▷ q) = (α_ hom inv₁ q).hom := by
    have hnat : hom ◁ (inv_fst.hom ▷ q) =
        (α_ hom (inv ≫ pQ) q).inv ≫ (hom ◁ inv_fst.hom) ▷ q ≫ (α_ hom inv₁ q).hom := by
      bicategory
    rw [hnat]
    have hcoh : (α_ hom inv pQ).inv ▷ q ≫ (α_ (hom ≫ inv) pQ q).hom ≫
        (α_ hom inv (pQ ≫ q)).hom ≫ hom ◁ (α_ inv pQ q).inv ≫
        (α_ hom (inv ≫ pQ) q).inv = 𝟙 _ := by bicategory
    rw [reassoc_of% hcoh, ← Bicategory.comp_whiskerRight_assoc,
      ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
      Bicategory.id_whiskerRight, Category.id_comp]
  rw [reassoc_of% h1', Iso.inv_hom_id_assoc]
  have hcancel_snd : hom ◁ inv₁_snd.inv ≫ hom ◁ inv₁_snd.hom = 𝟙 _ := by
    rw [← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id]
  rw [reassoc_of% hcancel_snd]
  have h2' : hom ◁ (inv_snd.inv ▷ h) =
      (α_ hom qV h).inv ≫ (hom ◁ inv_snd.inv) ▷ h ≫ (α_ hom (inv ≫ qQ) h).hom := by
    bicategory
  rw [reassoc_of% h2']
  have hnatL : (λ_ pQ).hom ▷ q ≫ isoQH.hom =
      (α_ (𝟙 Q) pQ q).hom ≫ (𝟙 Q) ◁ isoQH.hom ≫ (α_ (𝟙 Q) qQ h).inv ≫ (λ_ qQ).hom ▷ h := by
    bicategory
  rw [reassoc_of% hnatL]
  bicategory

private lemma pasting_counit_w
    (h1 : hom ◁ isoFHG.hom =
      (α_ hom pV f).inv ≫ firstProj.hom ▷ f ≫
        ((α_ pQ p f).hom ≫ pQ ◁ isoFG.hom ≫ (α_ pQ q g).inv ≫ isoQH.hom ▷ g ≫ (α_ qQ h g).hom) ≫
        secondProj.inv ▷ (h ≫ g) ≫ (α_ hom qV (h ≫ g)).hom)
    (h2 : inv₁ ◁ isoFG.hom =
      (α_ inv₁ p f).inv ≫ inv₁_fst.hom ▷ f ≫ (isoFHG.hom ≫ (α_ qV h g).inv) ≫
        inv₁_snd.inv ▷ g ≫ (α_ inv₁ q g).hom)
    (h3 : inv ◁ isoQH.hom =
      (α_ inv pQ q).inv ≫ inv_fst.hom ▷ q ≫ inv₁_snd.hom ≫ inv_snd.inv ▷ h ≫ (α_ inv qQ h).hom) :
    let counit_pV : (inv ≫ hom) ≫ pV ≅ 𝟙 V ≫ pV :=
      (α_ inv hom pV) ≪≫ Bicategory.whiskerLeftIso inv firstProj ≪≫ (α_ inv pQ p).symm ≪≫
        Bicategory.whiskerRightIso inv_fst p ≪≫ inv₁_fst ≪≫ (λ_ pV).symm
    let counit_qV : (inv ≫ hom) ≫ qV ≅ 𝟙 V ≫ qV :=
      (α_ inv hom qV) ≪≫ Bicategory.whiskerLeftIso inv secondProj ≪≫ inv_snd ≪≫ (λ_ qV).symm
    counit_pV.hom ▷ f ≫ (α_ (𝟙 V) pV f).hom ≫ (𝟙 V) ◁ isoFHG.hom ≫ (α_ (𝟙 V) qV (h ≫ g)).inv =
      (α_ (inv ≫ hom) pV f).hom ≫ (inv ≫ hom) ◁ isoFHG.hom ≫
        (α_ (inv ≫ hom) qV (h ≫ g)).inv ≫ counit_qV.hom ▷ (h ≫ g) := by
  intro counit_pV counit_qV
  have hcomp : (inv ≫ hom) ◁ isoFHG.hom =
      (α_ inv hom (pV ≫ f)).hom ≫ inv ◁ (hom ◁ isoFHG.hom) ≫
        (α_ inv hom (qV ≫ (h ≫ g))).inv := by
    simp
  rw [hcomp, h1]
  have hinv_pQ_iso : inv ◁ (pQ ◁ isoFG.hom) =
      (α_ inv pQ (p ≫ f)).inv ≫ (inv_fst.hom ▷ (p ≫ f)) ≫ inv₁ ◁ isoFG.hom ≫
        (inv_fst.inv ▷ (q ≫ g)) ≫ (α_ inv pQ (q ≫ g)).hom := by
    have hcomp2 : (inv ≫ pQ) ◁ isoFG.hom =
        (α_ inv pQ (p ≫ f)).hom ≫ inv ◁ (pQ ◁ isoFG.hom) ≫ (α_ inv pQ (q ≫ g)).inv := by
      simp
    rw [whiskerLeft_iso_conj inv_fst isoFG.hom] at hcomp2
    have hcomp3 : (α_ inv pQ (p ≫ f)).inv ≫ (inv_fst.hom ▷ (p ≫ f)) ≫ inv₁ ◁ isoFG.hom ≫
        (inv_fst.inv ▷ (q ≫ g)) ≫ (α_ inv pQ (q ≫ g)).hom =
        (α_ inv pQ (p ≫ f)).inv ≫ ((α_ inv pQ (p ≫ f)).hom ≫ inv ◁ (pQ ◁ isoFG.hom) ≫
          (α_ inv pQ (q ≫ g)).inv) ≫ (α_ inv pQ (q ≫ g)).hom := by
      simp only [← Category.assoc]
      congr 1
      simp only [Category.assoc, hcomp2]
    simpa [Category.assoc] using hcomp3.symm
  have hinv_isoQH_g : inv ◁ (isoQH.hom ▷ g) =
      (α_ inv (pQ ≫ q) g).inv ≫ (inv ◁ isoQH.hom) ▷ g ≫ (α_ inv (qQ ≫ h) g).hom := by
    bicategory
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  rw [hinv_pQ_iso, h2, hinv_isoQH_g, h3]
  simp only [counit_pV, counit_qV, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.comp_whiskerRight, Category.assoc]
  have h_mid : (inv_fst.inv ▷ (q ≫ g)) ≫ (α_ inv pQ (q ≫ g)).hom ≫
      inv ◁ (α_ pQ q g).inv ≫ (α_ inv (pQ ≫ q) g).inv ≫
      ((α_ inv pQ q).inv ▷ g) ≫ ((inv_fst.hom ▷ q) ▷ g) =
      (α_ inv₁ q g).inv := by
    have hnat : inv_fst.inv ▷ (q ≫ g) =
        (α_ inv₁ q g).inv ≫ (inv_fst.inv ▷ q) ▷ g ≫ (α_ (inv ≫ pQ) q g).hom := by
      bicategory
    rw [hnat]
    simp only [Category.assoc]
    have hcoh : (α_ (inv ≫ pQ) q g).hom ≫ (α_ inv pQ (q ≫ g)).hom ≫
        inv ◁ (α_ pQ q g).inv ≫ (α_ inv (pQ ≫ q) g).inv ≫ (α_ inv pQ q).inv ▷ g = 𝟙 _ := by
      bicategory
    rw [reassoc_of% hcoh, ← Bicategory.comp_whiskerRight,
      ← Bicategory.comp_whiskerRight, Iso.inv_hom_id, Bicategory.id_whiskerRight,
      Bicategory.id_whiskerRight, Category.comp_id]
  have h_inv_f : (inv ◁ (firstProj.hom ▷ f)) ≫ inv ◁ (α_ pQ p f).hom ≫
      (α_ inv pQ (p ≫ f)).inv ≫ (inv_fst.hom ▷ (p ≫ f)) ≫ (α_ inv₁ p f).inv ≫
      (inv₁_fst.hom ▷ f) =
      (α_ inv (hom ≫ pV) f).inv ≫ ((inv ◁ firstProj.hom) ▷ f) ≫
        ((α_ inv pQ p).inv ▷ f) ≫ ((inv_fst.hom ▷ p) ▷ f) ≫ (inv₁_fst.hom ▷ f) := by
    have h1' : inv ◁ (firstProj.hom ▷ f) =
        (α_ inv (hom ≫ pV) f).inv ≫ (inv ◁ firstProj.hom) ▷ f ≫ (α_ inv (pQ ≫ p) f).hom := by
      bicategory
    have h2' : inv_fst.hom ▷ (p ≫ f) =
        (α_ (inv ≫ pQ) p f).inv ≫ (inv_fst.hom ▷ p) ▷ f ≫ (α_ inv₁ p f).hom := by
      bicategory
    rw [h1', h2']
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    bicategory
  have h_end : ((inv_snd.inv ▷ h) ▷ g) ≫ ((α_ inv qQ h).hom ▷ g) ≫
      (α_ inv (qQ ≫ h) g).hom ≫ inv ◁ (α_ qQ h g).hom ≫
      inv ◁ (secondProj.inv ▷ (h ≫ g)) ≫ inv ◁ (α_ hom qV (h ≫ g)).hom ≫
      (α_ inv hom (qV ≫ (h ≫ g))).inv ≫ (α_ (inv ≫ hom) qV (h ≫ g)).inv ≫
      (α_ inv hom qV).hom ▷ (h ≫ g) ≫ (inv ◁ secondProj.hom) ▷ (h ≫ g) ≫
      inv_snd.hom ▷ (h ≫ g) =
      (α_ qV h g).hom := by
    have h1' : inv ◁ (secondProj.inv ▷ (h ≫ g)) =
        (α_ inv qQ (h ≫ g)).inv ≫ (inv ◁ secondProj.inv) ▷ (h ≫ g) ≫
          (α_ inv (hom ≫ qV) (h ≫ g)).hom := by
      bicategory
    rw [h1']
    simp only [Category.assoc]
    have hcancel_sp : ((inv ◁ secondProj.inv) ▷ (h ≫ g)) ≫
        (α_ inv (hom ≫ qV) (h ≫ g)).hom ≫ inv ◁ (α_ hom qV (h ≫ g)).hom ≫
        (α_ inv hom (qV ≫ (h ≫ g))).inv ≫ (α_ (inv ≫ hom) qV (h ≫ g)).inv ≫
        (α_ inv hom qV).hom ▷ (h ≫ g) ≫ (inv ◁ secondProj.hom) ▷ (h ≫ g) =
        𝟙 _ := by
      have hcoh : (α_ inv (hom ≫ qV) (h ≫ g)).hom ≫ inv ◁ (α_ hom qV (h ≫ g)).hom ≫
          (α_ inv hom (qV ≫ (h ≫ g))).inv ≫ (α_ (inv ≫ hom) qV (h ≫ g)).inv ≫
          (α_ inv hom qV).hom ▷ (h ≫ g) = 𝟙 _ := by
        bicategory
      rw [reassoc_of% hcoh, ← Bicategory.comp_whiskerRight,
        ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
        Bicategory.id_whiskerRight]
    rw [reassoc_of% hcancel_sp]
    have hnat_snd : inv_snd.hom ▷ (h ≫ g) =
        (α_ (inv ≫ qQ) h g).inv ≫ (inv_snd.hom ▷ h) ▷ g ≫ (α_ qV h g).hom := by
      bicategory
    rw [hnat_snd]
    have hcoh2 : ((α_ inv qQ h).hom ▷ g) ≫ (α_ inv (qQ ≫ h) g).hom ≫
        inv ◁ (α_ qQ h g).hom ≫ (α_ inv qQ (h ≫ g)).inv ≫ (α_ (inv ≫ qQ) h g).inv = 𝟙 _ := by
      bicategory
    rw [reassoc_of% hcoh2, ← Bicategory.comp_whiskerRight_assoc,
      ← Bicategory.comp_whiskerRight, Iso.inv_hom_id, Bicategory.id_whiskerRight,
      Bicategory.id_whiskerRight, Category.id_comp]
  rw [reassoc_of% h_mid, Iso.hom_inv_id_assoc]
  have hcancel_inv₁_snd : inv₁_snd.inv ▷ g ≫ inv₁_snd.hom ▷ g = 𝟙 _ := by
    rw [← Bicategory.comp_whiskerRight, Iso.inv_hom_id, Bicategory.id_whiskerRight]
  rw [reassoc_of% hcancel_inv₁_snd]
  rw [reassoc_of% h_end, Iso.inv_hom_id_assoc]
  have hpre : (α_ (inv ≫ hom) pV f).hom ≫ (α_ inv hom (pV ≫ f)).hom ≫
      inv ◁ (α_ hom pV f).inv ≫ inv ◁ (firstProj.hom ▷ f) ≫
      inv ◁ (α_ pQ p f).hom ≫ (α_ inv pQ (p ≫ f)).inv ≫
      inv_fst.hom ▷ (p ≫ f) ≫ (α_ inv₁ p f).inv ≫ inv₁_fst.hom ▷ f =
      (α_ inv hom pV).hom ▷ f ≫ (inv ◁ firstProj.hom) ▷ f ≫
        (α_ inv pQ p).inv ▷ f ≫ (inv_fst.hom ▷ p) ▷ f ≫ inv₁_fst.hom ▷ f := by
    rw [h_inv_f]
    bicategory
  rw [reassoc_of% hpre]
  have hnatL : ((λ_ pV).inv ▷ f) ≫ (α_ (𝟙 V) pV f).hom ≫ (𝟙 V) ◁ isoFHG.hom ≫
      (α_ (𝟙 V) qV (h ≫ g)).inv = isoFHG.hom ≫ ((λ_ qV).inv ▷ (h ≫ g)) := by
    bicategory
  rw [hnatL]

end BicategoryPasting

variable {C : Type u} [Category.{v₁} C]
variable {F G H J : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}


/-- The canonical comparison from an iterated pullback along a composite to the direct pullback,
including the coherence of its two projection comparisons with the fibre-product cells. -/
@[blueprint "dm_derived_base_change_pasting_geometry"]
theorem twoFibreProduct_baseChange_coherence
    (f : F ⟶ G) (g : H ⟶ G) (h : J ⟶ H) :
    Nonempty (TwoFibreProductBaseChangeCoherence f g h) := by
  let P := TauCeti.Stack.twoFiberProduct f g
  let p : P ⟶ F := TauCeti.Stack.twoFiberProduct.fst f g
  let q : P ⟶ H := TauCeti.Stack.twoFiberProduct.snd f g
  let Q := TauCeti.Stack.twoFiberProduct q h
  let pQ : Q ⟶ P := TauCeti.Stack.twoFiberProduct.fst q h
  let qQ : Q ⟶ J := TauCeti.Stack.twoFiberProduct.snd q h
  let V := TauCeti.Stack.twoFiberProduct f (h ≫ g)
  let pV : V ⟶ F := TauCeti.Stack.twoFiberProduct.fst f (h ≫ g)
  let qV : V ⟶ J := TauCeti.Stack.twoFiberProduct.snd f (h ≫ g)
  let e_hom : (pQ ≫ p) ≫ f ≅ qQ ≫ (h ≫ g) :=
    (α_ pQ p f) ≪≫ Bicategory.whiskerLeftIso pQ (TauCeti.Stack.twoFiberProduct.iso f g) ≪≫
      (α_ pQ q g).symm ≪≫ Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso q h) g ≪≫
      (α_ qQ h g)
  let hom : Q ⟶ V := TauCeti.Stack.twoFiberProduct.lift f (h ≫ g) (pQ ≫ p) qQ e_hom
  let firstProj : hom ≫ pV ≅ pQ ≫ p :=
    TauCeti.Stack.twoFiberProduct.liftCompFst f (h ≫ g) (pQ ≫ p) qQ e_hom
  let secondProj : hom ≫ qV ≅ qQ :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd f (h ≫ g) (pQ ≫ p) qQ e_hom
  let e_inv₁ : pV ≫ f ≅ (qV ≫ h) ≫ g :=
    TauCeti.Stack.twoFiberProduct.iso f (h ≫ g) ≪≫ (α_ qV h g).symm
  let inv₁ : V ⟶ P := TauCeti.Stack.twoFiberProduct.lift f g pV (qV ≫ h) e_inv₁
  let inv₁_fst : inv₁ ≫ p ≅ pV := TauCeti.Stack.twoFiberProduct.liftCompFst f g pV (qV ≫ h) e_inv₁
  let inv₁_snd : inv₁ ≫ q ≅ qV ≫ h :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd f g pV (qV ≫ h) e_inv₁
  let inv : V ⟶ Q := TauCeti.Stack.twoFiberProduct.lift q h inv₁ qV inv₁_snd
  let inv_fst : inv ≫ pQ ≅ inv₁ := TauCeti.Stack.twoFiberProduct.liftCompFst q h inv₁ qV inv₁_snd
  let inv_snd : inv ≫ qQ ≅ qV := TauCeti.Stack.twoFiberProduct.liftCompSnd q h inv₁ qV inv₁_snd
  have h1 := TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom f (h ≫ g) (pQ ≫ p) qQ e_hom
  have h2 := TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom f g pV (qV ≫ h) e_inv₁
  have h3 := TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom q h inv₁ qV inv₁_snd
  let unit_pQ_p : (𝟙 Q ≫ pQ) ≫ p ≅ ((hom ≫ inv) ≫ pQ) ≫ p :=
    Bicategory.whiskerRightIso (λ_ pQ) p ≪≫ firstProj.symm ≪≫
      Bicategory.whiskerLeftIso hom inv₁_fst.symm ≪≫ (α_ hom inv₁ p).symm ≪≫
      Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso hom inv_fst.symm ≪≫ (α_ hom inv pQ).symm) p
  let unit_pQ_q : (𝟙 Q ≫ pQ) ≫ q ≅ ((hom ≫ inv) ≫ pQ) ≫ q :=
    Bicategory.whiskerRightIso (λ_ pQ) q ≪≫ TauCeti.Stack.twoFiberProduct.iso q h ≪≫
      Bicategory.whiskerRightIso secondProj.symm h ≪≫ (α_ hom qV h) ≪≫
      Bicategory.whiskerLeftIso hom inv₁_snd.symm ≪≫ (α_ hom inv₁ q).symm ≪≫
      Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso hom inv_fst.symm ≪≫ (α_ hom inv pQ).symm) q
  let unit_pQ : 𝟙 Q ≫ pQ ≅ (hom ≫ inv) ≫ pQ :=
    TauCeti.Stack.twoFiberProduct.isoMk f g unit_pQ_p unit_pQ_q (pasting_unit_pQ_w h1 h2)
  let unit_qQ : 𝟙 Q ≫ qQ ≅ (hom ≫ inv) ≫ qQ :=
    λ_ qQ ≪≫ secondProj.symm ≪≫ Bicategory.whiskerLeftIso hom inv_snd.symm ≪≫ (α_ hom inv qQ).symm
  let unit : 𝟙 Q ≅ hom ≫ inv :=
    TauCeti.Stack.twoFiberProduct.isoMk q h unit_pQ unit_qQ
      (pasting_unit_w h3 unit_pQ (by
        rw [TauCeti.Stack.twoFiberProduct.isoMk_hom,
          TauCeti.Stack.twoFiberProduct.homMk_whiskerRight_snd]
        simp only [unit_pQ_q, Iso.trans_hom, Iso.symm_hom,
          Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom]
        rfl))
  let counit_pV : (inv ≫ hom) ≫ pV ≅ 𝟙 V ≫ pV :=
    (α_ inv hom pV) ≪≫ Bicategory.whiskerLeftIso inv firstProj ≪≫ (α_ inv pQ p).symm ≪≫
      Bicategory.whiskerRightIso inv_fst p ≪≫ inv₁_fst ≪≫ (λ_ pV).symm
  let counit_qV : (inv ≫ hom) ≫ qV ≅ 𝟙 V ≫ qV :=
    (α_ inv hom qV) ≪≫ Bicategory.whiskerLeftIso inv secondProj ≪≫ inv_snd ≪≫ (λ_ qV).symm
  let counit : inv ≫ hom ≅ 𝟙 V :=
    TauCeti.Stack.twoFiberProduct.isoMk f (h ≫ g) counit_pV counit_qV
      (pasting_counit_w h1 h2 h3)
  refine ⟨⟨Bicategory.Equivalence.mkOfAdjointifyCounit unit counit, secondProj, firstProj, ?_⟩⟩
  dsimp only [Bicategory.Equivalence.mkOfAdjointifyCounit, twoFibreProductComm, hom, firstProj, secondProj]
  rw [TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom]
  simp [e_hom]
  rfl

end HodgeAtoms.Stack
