module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Category

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms.SchemeEtaleZariski

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-- The compatibility of two derived tensor comparisons on the comparison objects, from the
formulas for each map on complexes. -/
theorem tensor_key_of_formulas {C' : Type u₃} {D' : Type u₄} [Category.{v₃} C']
    [Category.{v₄} D'] [MonoidalCategory C'] [MonoidalCategory D'] (gs : C' ⥤ D')
    {A B AB W : C'} (cS : A ⊗ B ≅ AB) (tS : W ≅ AB)
    {Gx Gy GAB Gz A' B' AB' AB'' Az T' : D'}
    (γx : gs.obj A ⟶ Gx) (γy : gs.obj B ⟶ Gy) (γAB : gs.obj AB ⟶ GAB) (γz : gs.obj W ⟶ Gz)
    (δg : gs.obj (A ⊗ B) ⟶ gs.obj A ⊗ gs.obj B)
    (pbx : Gx ⟶ A') (pby : Gy ⟶ B') (pbz : Gz ⟶ Az) (eδ : Az ⟶ T')
    (cG : Gx ⊗ Gy ⟶ AB') (cX : A' ⊗ B' ⟶ AB'') (Gtot : Gz ⟶ GAB)
    (δG : GAB ⟶ AB') (mbm : AB' ⟶ AB'') (tX : AB'' ⟶ T')
    (h1 : pbz ≫ eδ = Gtot ≫ δG ≫ mbm ≫ tX)
    (h2 : gs.map tS.hom ≫ γAB = γz ≫ Gtot)
    (h3 : δg ≫ (γx ⊗ₘ γy) ≫ cG = gs.map cS.hom ≫ γAB ≫ δG)
    (h4 : (pbx ⊗ₘ pby) ≫ cX = cG ≫ mbm) :
    γz ≫ pbz ≫ eδ =
      gs.map (tS.hom ≫ cS.inv) ≫ δg ≫ ((γx ≫ pbx) ⊗ₘ (γy ≫ pby)) ≫ cX ≫ tX := by
  have hc : gs.map cS.inv ≫ gs.map cS.hom = 𝟙 _ := by
    rw [← gs.map_comp, Iso.inv_hom_id, gs.map_id]
  rw [← tensorHom_comp_tensorHom, Category.assoc, reassoc_of% h4, reassoc_of% h3, gs.map_comp,
    Category.assoc, reassoc_of% hc, reassoc_of% h2, h1]

/-- A comparison of two composite functors respects two tensor comparisons at a pair of objects,
given formulas for all the maps on comparison objects. -/
theorem tensor_compat_of_formulas {C : Type u₁} {D : Type u₂} {C' : Type u₃} {D' : Type u₄}
    [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} C'] [Category.{v₄} D']
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory C'] [MonoidalCategory D']
    {iS : C ⥤ C'} {iX : D ⥤ D'} {L : C ⥤ D} {gs : C' ⥤ D'} (c : iS ⋙ gs ≅ L ⋙ iX)
    (P Q Z : C) (d : Z ≅ P ⊗ Q) (δL : L.obj (P ⊗ Q) ⟶ L.obj P ⊗ L.obj Q)
    (eS : iS.obj P ⊗ iS.obj Q ≅ iS.obj (P ⊗ Q))
    (eX : iX.obj (L.obj P) ⊗ iX.obj (L.obj Q) ≅ iX.obj (L.obj P ⊗ L.obj Q))
    (δg : gs.obj (iS.obj P ⊗ iS.obj Q) ⟶ gs.obj (iS.obj P) ⊗ gs.obj (iS.obj Q))
    {FP FQ FZ V : D} (κP : L.obj P ≅ FP) (κQ : L.obj Q ≅ FQ) (κZ : L.obj Z ≅ FZ)
    (m : FZ ⟶ V) (v : V ⟶ FP ⊗ FQ)
    (hpsm : L.map d.hom ≫ δL ≫ (κP.hom ⊗ₘ κQ.hom) = κZ.hom ≫ m ≫ v)
    {A B W : C'} (aP : iS.obj P ≅ A) (aQ : iS.obj Q ≅ B) (aZ : iS.obj Z ≅ W) (t : A ⊗ B ≅ W)
    (hS : eS.hom = (aP.hom ⊗ₘ aQ.hom) ≫ t.hom ≫ aZ.inv ≫ iS.map d.hom)
    (δg' : gs.obj (A ⊗ B) ⟶ gs.obj A ⊗ gs.obj B)
    (hδ : gs.map (aP.hom ⊗ₘ aQ.hom) ≫ δg' = δg ≫ (gs.map aP.hom ⊗ₘ gs.map aQ.hom))
    {A' B' T' : D'} (bP : iX.obj FP ≅ A') (bQ : iX.obj FQ ≅ B') (bV : iX.obj V ≅ T')
    (t' : A' ⊗ B' ⟶ T') (eF : iX.obj FP ⊗ iX.obj FQ ⟶ iX.obj (FP ⊗ FQ))
    (hX : eF = (bP.hom ⊗ₘ bQ.hom) ≫ t' ≫ bV.inv ≫ iX.map v)
    (heX : (iX.map κP.hom ⊗ₘ iX.map κQ.hom) ≫ eF = eX.hom ≫ iX.map (κP.hom ⊗ₘ κQ.hom))
    {Gx Gy Gz Az : D'} (γx : gs.obj A ⟶ Gx) (γy : gs.obj B ⟶ Gy) (γz : gs.obj W ⟶ Gz)
    (pbx : Gx ⟶ A') (pby : Gy ⟶ B') (pbz : Gz ⟶ Az) (bZ : iX.obj FZ ≅ Az)
    (hqP : c.hom.app P ≫ iX.map κP.hom = gs.map aP.hom ≫ γx ≫ pbx ≫ bP.inv)
    (hqQ : c.hom.app Q ≫ iX.map κQ.hom = gs.map aQ.hom ≫ γy ≫ pby ≫ bQ.inv)
    (hqZ : c.hom.app Z ≫ iX.map κZ.hom = gs.map aZ.hom ≫ γz ≫ pbz ≫ bZ.inv)
    (eδ : Az ⟶ T') (hm : bZ.inv ≫ iX.map m = eδ ≫ bV.inv)
    (hkey : γz ≫ pbz ≫ eδ =
      gs.map t.inv ≫ δg' ≫ ((γx ≫ pbx) ⊗ₘ (γy ≫ pby)) ≫ t') :
    c.hom.app (P ⊗ Q) ≫ iX.map δL =
      gs.map eS.inv ≫ δg ≫ (c.hom.app P ⊗ₘ c.hom.app Q) ≫ eX.hom := by
  have hc : gs.map (iS.map d.hom) ≫ c.hom.app (P ⊗ Q) =
      c.hom.app Z ≫ iX.map (L.map d.hom) := c.hom.naturality d.hom
  have lhs : gs.map (iS.map d.hom) ≫ (c.hom.app (P ⊗ Q) ≫ iX.map δL) ≫
        iX.map (κP.hom ⊗ₘ κQ.hom) =
      gs.map aZ.hom ≫ γz ≫ pbz ≫ eδ ≫ bV.inv ≫ iX.map v := by
    simp only [Category.assoc]
    rw [reassoc_of% hc, ← iX.map_comp, ← iX.map_comp, hpsm, iX.map_comp, iX.map_comp,
      reassoc_of% hqZ, reassoc_of% hm]
  have hd : iS.map d.hom ≫ eS.inv = aZ.hom ≫ t.inv ≫ (aP.inv ⊗ₘ aQ.inv) := by
    have ha : (aP.inv ⊗ₘ aQ.inv) ≫ (aP.hom ⊗ₘ aQ.hom) = 𝟙 _ := by
      rw [tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id]
    rw [Iso.comp_inv_eq, hS]
    simp only [Category.assoc]
    rw [reassoc_of% ha, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  have hδ' : gs.map (aP.inv ⊗ₘ aQ.inv) ≫ δg = δg' ≫ (gs.map aP.inv ⊗ₘ gs.map aQ.inv) := by
    have h1 : gs.map (aP.inv ⊗ₘ aQ.inv) ≫ gs.map (aP.hom ⊗ₘ aQ.hom) = 𝟙 _ := by
      rw [← gs.map_comp, tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id,
        id_tensorHom_id, gs.map_id]
    have h2 : (gs.map aP.hom ⊗ₘ gs.map aQ.hom) ≫ (gs.map aP.inv ⊗ₘ gs.map aQ.inv) = 𝟙 _ := by
      rw [tensorHom_comp_tensorHom, ← gs.map_comp, ← gs.map_comp, Iso.hom_inv_id,
        Iso.hom_inv_id, gs.map_id, gs.map_id, id_tensorHom_id]
    have h3 := congrArg
      (fun k => gs.map (aP.inv ⊗ₘ aQ.inv) ≫ k ≫ (gs.map aP.inv ⊗ₘ gs.map aQ.inv)) hδ
    simp only [Category.assoc, reassoc_of% h1, h2, Category.comp_id] at h3
    exact h3.symm
  have hP : (gs.map aP.inv ⊗ₘ gs.map aQ.inv) ≫ (c.hom.app P ⊗ₘ c.hom.app Q) ≫
        (iX.map κP.hom ⊗ₘ iX.map κQ.hom) =
      (γx ≫ pbx ≫ bP.inv) ⊗ₘ (γy ≫ pby ≫ bQ.inv) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hqP, hqQ,
      ← gs.map_comp_assoc, ← gs.map_comp_assoc, Iso.inv_hom_id, Iso.inv_hom_id, gs.map_id,
      gs.map_id, Category.id_comp, Category.id_comp]
  have hbb : ((γx ≫ pbx ≫ bP.inv) ⊗ₘ (γy ≫ pby ≫ bQ.inv)) ≫ (bP.hom ⊗ₘ bQ.hom) =
      (γx ≫ pbx) ⊗ₘ (γy ≫ pby) := by
    rw [tensorHom_comp_tensorHom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have rhs : gs.map (iS.map d.hom) ≫
        (gs.map eS.inv ≫ δg ≫ (c.hom.app P ⊗ₘ c.hom.app Q) ≫ eX.hom) ≫
        iX.map (κP.hom ⊗ₘ κQ.hom) =
      gs.map aZ.hom ≫ gs.map t.inv ≫ δg' ≫ ((γx ≫ pbx) ⊗ₘ (γy ≫ pby)) ≫ t' ≫ bV.inv ≫
        iX.map v := by
    simp only [Category.assoc]
    rw [← gs.map_comp_assoc, hd, gs.map_comp, gs.map_comp]
    simp only [Category.assoc]
    rw [← heX, reassoc_of% hδ', reassoc_of% hP, hX, reassoc_of% hbb]
  have : IsIso (κP.hom ⊗ₘ κQ.hom) := (κP ⊗ᵢ κQ).isIso_hom
  rw [← cancel_mono (iX.map (κP.hom ⊗ₘ κQ.hom)), ← cancel_epi (gs.map (iS.map d.hom)), lhs, rhs,
    reassoc_of% hkey]

end HodgeAtoms.SchemeEtaleZariski

end
