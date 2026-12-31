module
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public section

open CategoryTheory Opposite
namespace HodgeAtoms

/-- Comparing the two marked chart evaluations intertwines their conjugated
section arrow with the given arrow on the quotient. -/
theorem markedChartConjugation {C D : Type*} [Category* C] [Category* D]
    (Φ : Cᵒᵖ ⥤ D) {x y u v : C} {X Y : D} (i : x ≅ u) (j : y ≅ v)
    (a : u ⟶ v) (b : Φ.obj (op x) ⟶ X) (d : Φ.obj (op y) ⟶ Y)
    (l : Φ.obj (op u) ≅ X) (r : Φ.obj (op v) ≅ Y)
    (hl : l.hom = Φ.map i.hom.op ≫ b) (hr : r.hom = Φ.map j.hom.op ≫ d)
    (f : Y ⟶ X) (hf : f = r.inv ≫ Φ.map a.op ≫ l.hom) :
    Φ.map (i.hom ≫ a ≫ j.inv).op ≫ b = d ≫ f := by
  have hd : d ≫ r.inv = Φ.map j.inv.op := by
    apply (cancel_mono r.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, hr, ← Φ.map_comp_assoc,
      ← op_comp, Iso.hom_inv_id, op_id, Φ.map_id, Category.id_comp]
  rw [hf, ← Category.assoc d r.inv, hd, hl]
  simp only [op_comp, Φ.map_comp, Category.assoc]

/-- Transporting the source and target of a marked arrow by vertical isomorphisms
preserves the arrow on the base up to transport of its endpoints. -/
theorem markedArrowConjugation {C D : Type*} [Category* C] [Category* D]
    (P : C ⥤ D) {x y x' y' u v : C} {s t z : D}
    (ex : x = x') (ey : y = y') (i : x' ≅ u) (j : y' ≅ v)
    (a : u ⟶ v) (g : z ⟶ z)
    (hi : ∃ h, P.map i.hom = eqToHom h) (hj : ∃ h, P.map j.hom = eqToHom h)
    (ha : ∃ h h', P.map a = eqToHom h ≫ g ≫ eqToHom h')
    (p : s = P.obj x) (q : t = P.obj y) :
    ∃ h h', eqToHom p ≫ P.map ((eqToIso ex ≪≫ i).hom ≫ a ≫ (eqToIso ey ≪≫ j).inv) ≫
      eqToHom q.symm = eqToHom h ≫ g ≫ eqToHom h' := by
  subst x' y'
  obtain ⟨h₁, hi⟩ := hi
  obtain ⟨h₂, hj⟩ := hj
  obtain ⟨h₃,h₄,ha⟩ := ha
  have he : P.map j.inv = eqToHom h₂.symm := by
    apply (cancel_epi (P.map j.hom)).mp
    rw [← P.map_comp, Iso.hom_inv_id, P.map_id, hj, eqToHom_trans, eqToHom_refl]
  refine ⟨p.trans (h₁.trans h₃), h₄.trans (h₂.symm.trans q.symm), ?_⟩
  simp only [eqToIso_refl, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv,
    Category.id_comp, Category.comp_id, P.map_comp, hi, ha, he, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans]
end HodgeAtoms
