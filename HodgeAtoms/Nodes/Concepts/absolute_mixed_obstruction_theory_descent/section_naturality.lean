module
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public section
open CategoryTheory Opposite
namespace HodgeAtoms

/-- A marked comparison intertwines restriction of sections when the chart
maps the corresponding triangle to a commuting triangle. -/
theorem markedSectionNaturality {C D : Type*} [Category* C] [Category* D]
    (Φ : Cᵒᵖ ⥤ D) {x y z u v : C} {X Y : D}
    (i : x ≅ u) (j : y ≅ v) (a : v ⟶ u) (e : x ⟶ z) [IsIso e] (m : y ⟶ z)
    (b : Φ.obj (op x) ⟶ X) (d : Φ.obj (op y) ⟶ Y)
    (t : Φ.obj (op z) ⟶ Y) (f : X ⟶ Y)
    (he : j.hom ≫ a ≫ i.inv ≫ e = m)
    (hm : Φ.map m.op ≫ d = t)
    (hf : Φ.map e.op ≫ b ≫ f = t) :
    Φ.map a.op ≫ Φ.map j.hom.op ≫ d = (Φ.map i.hom.op ≫ b) ≫ f := by
  subst m
  apply (cancel_epi (Φ.map i.inv.op)).mp
  apply (cancel_epi (Φ.map e.op)).mp
  simp only [op_comp, Φ.map_comp, Category.assoc] at hm
  rw [hm, Category.assoc, ← Φ.map_comp_assoc i.inv.op i.hom.op,
    ← op_comp, Iso.hom_inv_id, op_id, Φ.map_id, Category.id_comp, hf]
end HodgeAtoms
