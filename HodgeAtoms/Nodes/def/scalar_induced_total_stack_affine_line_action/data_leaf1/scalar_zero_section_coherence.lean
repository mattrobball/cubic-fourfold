module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_naturality
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_naturality.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_coherence_identity_fiber
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_coherence_composition_fiber
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom.api

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open Pseudofunctor.CoGrothendieck (forget)

universe vc uc v u w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

set_option quotPrecheck false

set_option backward.isDefEq.respectTransparency false in
/-- The identity comparison is one of the two independent coherence laws. -/
private theorem scalarZeroRestriction_identity_coherence_helper :
    let E := totalStack P
    let z := fun a : LocallyDiscrete Cᵒᵖ => (scalarZeroApp L a.as.unop).toCatHom
    (∀ (a : LocallyDiscrete Cᵒᵖ),
      (Cat.Hom.isoMk (scalarZeroRestriction L (𝟙 a.as.unop))).hom ≫
        z a ◁ (E.mapId a).hom =
      (X.mapId a).hom ▷ z a ≫ (λ_ (z a)).hom ≫ (ρ_ (z a)).inv) := by
  show ∀ a : LocallyDiscrete Cᵒᵖ,
      (Cat.Hom.isoMk (scalarZeroRestriction L (𝟙 a.as.unop))).hom ≫
        (scalarZeroApp L a.as.unop).toCatHom ◁ ((totalStack P).mapId a).hom =
      (X.mapId a).hom ▷ (scalarZeroApp L a.as.unop).toCatHom ≫
        (λ_ ((scalarZeroApp L a.as.unop).toCatHom)).hom ≫
          (ρ_ ((scalarZeroApp L a.as.unop).toCatHom)).inv
  intro a
  ext x
  simp only [Cat.Hom₂.comp_app]
  simp only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂]
  have hbase : (((Cat.Hom.isoMk (scalarZeroRestriction L (𝟙 a.as.unop))).hom ≫
        (scalarZeroApp L a.as.unop).toCatHom ◁ ((totalStack P).mapId a).hom).toNatTrans.app x).base =
      (((X.mapId a).hom ▷ (scalarZeroApp L a.as.unop).toCatHom ≫
        (λ_ ((scalarZeroApp L a.as.unop).toCatHom)).hom ≫
          (ρ_ ((scalarZeroApp L a.as.unop).toCatHom)).inv).toNatTrans.app x).base := by
    simp only [Cat.Hom₂.comp_app]
    simp only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂, scalarZeroRestriction_hom_app]
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
    simp only [Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app]
    have h1 : (scalarZeroRestrictionApp L (𝟙 (unop a.as)) x).hom.base = 𝟙 _ := rfl
    erw [h1, Category.id_comp]
    have hB : (((totalStack P).mapId a).hom.toNatTrans.app
        ((scalarZeroApp L (unop a.as)).toCatHom.toFunctor.obj x)).base =
        (X.mapId a).hom.toNatTrans.app x := rfl
    have hC : ((scalarZeroApp L (unop a.as)).toCatHom.toFunctor.map
        ((X.mapId a).hom.toNatTrans.app x)).base =
        (X.mapId a).hom.toNatTrans.app x := rfl
    erw [hB]
    simp
    erw [Category.comp_id, Category.comp_id]
  have hfiber := scalarZeroRestriction_identity_fiber L a x hbase
  exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ hbase hfiber

set_option backward.isDefEq.respectTransparency false in
/-- The composition comparison is the other independent coherence law. -/
private theorem scalarZeroRestriction_composition_coherence_helper :
    let E := totalStack P
    let z := fun a : LocallyDiscrete Cᵒᵖ => (scalarZeroApp L a.as.unop).toCatHom
    (∀ {a b c : LocallyDiscrete Cᵒᵖ} (gOp : a ⟶ b) (hOp : b ⟶ c),
      (Cat.Hom.isoMk (scalarZeroRestriction L (gOp ≫ hOp).as.unop)).hom ≫
        z a ◁ (E.mapComp gOp hOp).hom =
      (X.mapComp gOp hOp).hom ▷ z c ≫
        (α_ (X.map gOp) (X.map hOp) (z c)).hom ≫
        X.map gOp ◁ (Cat.Hom.isoMk (scalarZeroRestriction L hOp.as.unop)).hom ≫
        (α_ (X.map gOp) (z b) (E.map hOp)).inv ≫
        (Cat.Hom.isoMk (scalarZeroRestriction L gOp.as.unop)).hom ▷ E.map hOp ≫
        (α_ (z a) (E.map gOp) (E.map hOp)).hom) := by
  show ∀ {a b c : LocallyDiscrete Cᵒᵖ} (gOp : a ⟶ b) (hOp : b ⟶ c),
      (Cat.Hom.isoMk (scalarZeroRestriction L (gOp ≫ hOp).as.unop)).hom ≫
        (scalarZeroApp L a.as.unop).toCatHom ◁ ((totalStack P).mapComp gOp hOp).hom =
      (X.mapComp gOp hOp).hom ▷ (scalarZeroApp L c.as.unop).toCatHom ≫
        (α_ (X.map gOp) (X.map hOp) ((scalarZeroApp L c.as.unop).toCatHom)).hom ≫
        X.map gOp ◁ (Cat.Hom.isoMk (scalarZeroRestriction L hOp.as.unop)).hom ≫
        (α_ (X.map gOp) ((scalarZeroApp L b.as.unop).toCatHom) ((totalStack P).map hOp)).inv ≫
        (Cat.Hom.isoMk (scalarZeroRestriction L gOp.as.unop)).hom ▷ (totalStack P).map hOp ≫
        (α_ ((scalarZeroApp L a.as.unop).toCatHom) ((totalStack P).map gOp)
          ((totalStack P).map hOp)).hom
  intro a b c gOp hOp
  ext x
  simp only [Cat.Hom₂.comp_app]
  simp only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂]
  have hbase : (((Cat.Hom.isoMk (scalarZeroRestriction L (gOp ≫ hOp).as.unop)).hom ≫
        (scalarZeroApp L a.as.unop).toCatHom ◁ ((totalStack P).mapComp gOp hOp).hom).toNatTrans.app x).base =
      (((X.mapComp gOp hOp).hom ▷ (scalarZeroApp L c.as.unop).toCatHom ≫
        (α_ (X.map gOp) (X.map hOp) ((scalarZeroApp L c.as.unop).toCatHom)).hom ≫
        X.map gOp ◁ (Cat.Hom.isoMk (scalarZeroRestriction L hOp.as.unop)).hom ≫
        (α_ (X.map gOp) ((scalarZeroApp L b.as.unop).toCatHom) ((totalStack P).map hOp)).inv ≫
        (Cat.Hom.isoMk (scalarZeroRestriction L gOp.as.unop)).hom ▷ (totalStack P).map hOp ≫
        (α_ ((scalarZeroApp L a.as.unop).toCatHom) ((totalStack P).map gOp)
          ((totalStack P).map hOp)).hom).toNatTrans.app x).base := by
    simp only [Cat.Hom₂.comp_app]
    simp only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂, scalarZeroRestriction_hom_app]
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
    simp only [Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app]
    have hA : (scalarZeroRestrictionApp L (gOp ≫ hOp).as.unop x).hom.base = 𝟙 _ := rfl
    have hB : (((totalStack P).mapComp gOp hOp).hom.toNatTrans.app
        ((scalarZeroApp L (unop a.as)).toCatHom.toFunctor.obj x)).base =
        (X.mapComp gOp hOp).hom.toNatTrans.app x := by
      change (totalStackMapCompHom P gOp.as.unop hOp.as.unop
        ((scalarZeroApp L (unop a.as)).toCatHom.toFunctor.obj x)).base = _
      rw [totalStackMapCompHom_eq]
      rfl
    erw [hA, Category.id_comp, hB]
    simp
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_id_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_id_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_id_base]
    have hD : (scalarZeroRestrictionApp L hOp.as.unop ((X.map gOp).toFunctor.obj x)).hom.base = 𝟙 _ := rfl
    erw [hD, Category.id_comp, Category.id_comp]
    have hG : (scalarZeroRestrictionApp L gOp.as.unop x).hom.base = 𝟙 _ := rfl
    have hF : (((totalStack P).map hOp).toFunctor.map (scalarZeroRestrictionApp L gOp.as.unop x).hom).base = 𝟙 _ := by
      change (totalStackMapHom P hOp.as.unop ((scalarZeroRestrictionApp L gOp.as.unop x).hom)).base = 𝟙 _
      simp [totalStackMapHom, hG]
      rfl
    erw [hF, Category.comp_id, Category.comp_id, Category.comp_id]
    rfl
  have hfiber := scalarZeroRestriction_composition_fiber L gOp hOp x hbase
  exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ hbase hfiber

set_option backward.isDefEq.respectTransparency false in
/-- The zero-section restriction isomorphisms respect the identity and composition
comparisons of `X` and `totalStack P`. In the composition clause the arrows are
written in the opposite test category, so `gOp ≫ hOp` represents `h ≫ g` in `C`. -/
@[blueprint "scalar_zero_section_coherence"]
theorem scalarZeroRestriction_coherence :
    let E := totalStack P
    let z := fun a : LocallyDiscrete Cᵒᵖ => (scalarZeroApp L a.as.unop).toCatHom
    (∀ (a : LocallyDiscrete Cᵒᵖ),
      (Cat.Hom.isoMk (scalarZeroRestriction L (𝟙 a.as.unop))).hom ≫
        z a ◁ (E.mapId a).hom =
      (X.mapId a).hom ▷ z a ≫ (λ_ (z a)).hom ≫ (ρ_ (z a)).inv) ∧
    (∀ {a b c : LocallyDiscrete Cᵒᵖ} (gOp : a ⟶ b) (hOp : b ⟶ c),
      (Cat.Hom.isoMk (scalarZeroRestriction L (gOp ≫ hOp).as.unop)).hom ≫
        z a ◁ (E.mapComp gOp hOp).hom =
      (X.mapComp gOp hOp).hom ▷ z c ≫
        (α_ (X.map gOp) (X.map hOp) (z c)).hom ≫
        X.map gOp ◁ (Cat.Hom.isoMk (scalarZeroRestriction L hOp.as.unop)).hom ≫
        (α_ (X.map gOp) (z b) (E.map hOp)).inv ≫
        (Cat.Hom.isoMk (scalarZeroRestriction L gOp.as.unop)).hom ▷ E.map hOp ≫
        (α_ (z a) (E.map gOp) (E.map hOp)).hom) := by
  exact ⟨scalarZeroRestriction_identity_coherence_helper L,
    scalarZeroRestriction_composition_coherence_helper L⟩

end HodgeAtoms.Stack
