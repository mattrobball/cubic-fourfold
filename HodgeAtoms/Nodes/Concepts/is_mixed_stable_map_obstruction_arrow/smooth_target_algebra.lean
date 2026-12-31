module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso

public section
open CategoryTheory
namespace HodgeAtoms.Stack

theorem smoothTargetComparison_assemble {C : Type*} [Category C]
    {J : C ⥤ C} (u : J ≅ 𝟭 C)
    {A L V D X Y Z : C} (d : A ⟶ L) (l : J.obj L ⟶ V) (g : D ⟶ V)
    {x : X ⟶ V} {y : Y ⟶ V} {z z' z'' : Z ⟶ V}
    (hx : ∃ i : X ≅ J.obj A, i.hom ≫ (J.map d ≫ l) = x)
    (hy : ∃ i : X ≅ Y, i.hom ≫ y = x)
    (hz : ∃ i : Y ≅ Z, i.hom ≫ z = y)
    (ha : ∃ i : Z ≅ Z, i.hom ≫ z' = z)
    (he : z' = z'')
    (hg : ∃ i : Z ≅ D, i.hom ≫ g = z'') :
    ∃ i : A ≅ D, i.hom ≫ g = d ≫ u.inv.app L ≫ l := by
  obtain ⟨a, ha'⟩ := hx
  obtain ⟨b, hb⟩ := hy
  obtain ⟨c, hc⟩ := hz
  obtain ⟨e, hE⟩ := ha
  obtain ⟨f, hf⟩ := hg
  refine ⟨(u.app A).symm ≪≫ a.symm ≪≫ b ≪≫ c ≪≫ e ≪≫ f, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Category.assoc]
  rw [hf, ← he, hE, hc, hb, ← ha', Iso.inv_hom_id_assoc]
  have hn : d ≫ u.inv.app L = u.inv.app A ≫ J.map d := u.inv.naturality d
  rw [← Category.assoc, ← hn, Category.assoc]

end HodgeAtoms.Stack
