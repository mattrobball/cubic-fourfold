module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso
public section
open CategoryTheory
namespace HodgeAtoms.Stack

theorem cotangent_comm_algebra
    {C0 C1 : Type*} [Category C0] [Category C1]
    (L₁ : C0 ⥤ C1) (JM : C0 ⥤ C0) (JU : C1 ⥤ C1) (Lc1 Lc2 : C0 ⥤ C1)
    {K₁ KT : C0} {L₁_obj LV : C1}
    (uM : JM ≅ 𝟭 C0) (uU : JU ≅ 𝟭 C1)
    (comp1 : Lc1 ≅ L₁ ⋙ JU) (comp2 : Lc2 ≅ JM ⋙ L₁) (two : Lc1 ≅ Lc2)
    (m_raw : JM.obj K₁ ⟶ KT) (l_raw : JU.obj L₁_obj ⟶ LV)
    (c₁ : L₁.obj K₁ ⟶ L₁_obj) (cT : L₁.obj KT ⟶ LV)
    (hcomp_eq : comp1.hom.app K₁ ≫ JU.map c₁ ≫ l_raw =
      two.hom.app K₁ ≫ comp2.hom.app K₁ ≫ L₁.map m_raw ≫ cT)
    (hθ_coh : uU.inv.app (L₁.obj K₁) ≫ comp1.inv.app K₁ ≫ two.hom.app K₁ ≫ comp2.hom.app K₁ =
      L₁.map (uM.inv.app K₁)) :
    L₁.map (uM.inv.app K₁ ≫ m_raw) ≫ cT = c₁ ≫ (uU.inv.app L₁_obj ≫ l_raw) := by
  have hc₁_nat : c₁ ≫ uU.inv.app L₁_obj = uU.inv.app (L₁.obj K₁) ≫ JU.map c₁ :=
    uU.inv.naturality c₁
  calc
    L₁.map (uM.inv.app K₁ ≫ m_raw) ≫ cT
      = L₁.map (uM.inv.app K₁) ≫ L₁.map m_raw ≫ cT := by
          rw [Functor.map_comp, Category.assoc]
    _ = uU.inv.app (L₁.obj K₁) ≫ comp1.inv.app K₁ ≫
          (two.hom.app K₁ ≫ comp2.hom.app K₁ ≫ L₁.map m_raw ≫ cT) := by
          rw [← hθ_coh]; simp only [Category.assoc]
    _ = uU.inv.app (L₁.obj K₁) ≫ comp1.inv.app K₁ ≫ (comp1.hom.app K₁ ≫ JU.map c₁ ≫ l_raw) := by
          rw [← hcomp_eq]
    _ = uU.inv.app (L₁.obj K₁) ≫ JU.map c₁ ≫ l_raw := by
          simp only [Iso.inv_hom_id_app_assoc]
    _ = c₁ ≫ (uU.inv.app L₁_obj ≫ l_raw) := by
          rw [← Category.assoc, ← hc₁_nat, Category.assoc]

end HodgeAtoms.Stack
