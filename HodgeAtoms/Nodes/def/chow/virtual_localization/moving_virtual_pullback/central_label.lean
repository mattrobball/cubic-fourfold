module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso

public section
open CategoryTheory

namespace HodgeAtoms.Stack

/-- Centrality removes dependence on the chosen comparison to a labelled object. -/
theorem central_comparison_intertwines {C : Type*} [Category* C] {X Y E L W : C}
    (t : X ⟶ X) (m : Y ⟶ Y) (l : L ⟶ L)
    (χ : X ≅ E) (i : E ≅ L) (c : Y ≅ L) (d : X ≅ Y)
    (v : E ⟶ W) [Mono v]
    (ht : t ≫ χ.hom ≫ v = χ.hom ≫ i.hom ≫ l ≫ i.inv ≫ v)
    (hm : m ≫ c.hom = c.hom ≫ l)
    (hc : t ≫ (χ.hom ≫ i.hom ≫ c.inv ≫ d.inv) =
      (χ.hom ≫ i.hom ≫ c.inv ≫ d.inv) ≫ t) :
    t ≫ d.hom = d.hom ≫ m := by
  have h : t ≫ χ.hom = χ.hom ≫ i.hom ≫ l ≫ i.inv := by
    apply (cancel_mono v).mp
    simpa only [Category.assoc] using ht
  let e := χ ≪≫ i ≪≫ c.symm
  have he : t ≫ e.hom = e.hom ≫ m := by
    apply (cancel_mono c.hom).mp
    change (t ≫ χ.hom ≫ i.hom ≫ c.inv) ≫ c.hom =
      ((χ.hom ≫ i.hom ≫ c.inv) ≫ m) ≫ c.hom
    rw [Category.assoc, Category.assoc _ m, hm]
    simp only [Category.assoc, c.inv_hom_id, c.inv_hom_id_assoc, Category.comp_id]
    rw [← Category.assoc t, h]
    simp only [Category.assoc, i.inv_hom_id, Category.comp_id]
  have hk : t ≫ e.hom ≫ d.inv = (e.hom ≫ d.inv) ≫ t := by
    simpa only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc] using hc
  apply (cancel_epi (e.hom ≫ d.inv)).mp
  rw [← Category.assoc _ t, ← hk]
  simp only [Category.assoc, d.inv_hom_id, d.inv_hom_id_assoc, Category.comp_id, he]

end HodgeAtoms.Stack
