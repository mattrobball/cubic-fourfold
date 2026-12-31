module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.section_family

/-!
# The object classifying the points of one total space

If the total space of `z` is represented by the base of an object `v` of `U` whose section is the
universal point, then `v` represents the arrows from the image of `U` to `z`.
-/

public section
open CategoryTheory Opposite

universe v u

namespace HodgeAtoms.Stack

variable {S : Type u} [Category.{v} S] {M U : Type*} [Category* M] [Category* U]
  {P : U ⥤ M} {b : M ⥤ S} {Φ : M ⥤ Sᵒᵖ ⥤ Type v} {p : Φ ⟶ b ⋙ yoneda}
  (F : SectionFamily P b Φ p) {z : M} {v : U} (c : P.obj v ⟶ z)
  (e : Φ.obj z ≅ yoneda.obj (b.obj (P.obj v))) (he : F.sec v ≫ Φ.map c = e.inv)

include he in
/-- The base of an arrow into the universal point is the point given by the section. -/
theorem SectionFamily.map_base_eq {w : U} (a : w ⟶ v) :
    yoneda.map (b.map (P.map a)) = F.sec w ≫ Φ.map (P.map a ≫ c) ≫ e.hom := by
  rw [Φ.map_comp, Category.assoc, ← Category.assoc, F.nat, Category.assoc, reassoc_of% he,
    Iso.inv_hom_id, Category.comp_id]

include he in
/-- The structure map of the total space, read on the universal point. -/
theorem SectionFamily.map_point_base : yoneda.map (b.map c) = e.inv ≫ p.app z := by
  have h : Φ.map c ≫ p.app z = p.app (P.obj v) ≫ yoneda.map (b.map c) := p.naturality c
  rw [← he, Category.assoc, h, ← Category.assoc, F.over, Category.id_comp]

include he in
/-- Every arrow to `z` factors in exactly one way through the universal point. -/
theorem SectionFamily.existsUnique_arrow
    (cart : ∀ {x y z : M} (c : y ⟶ z) (d : x ⟶ z) (f : b.obj x ⟶ b.obj y),
      f ≫ b.map c = b.map d → ∃! t : x ⟶ y, b.map t = f ∧ t ≫ c = d)
    (mono : ∀ {y z : M} (c : y ⟶ z) {T : S} (q q' : yoneda.obj T ⟶ Φ.obj y),
      q ≫ Φ.map c = q' ≫ Φ.map c → q ≫ p.app y = q' ≫ p.app y → q = q')
    (w : U) (d : P.obj w ⟶ z) : ∃! a : w ⟶ v, P.map a ≫ c = d := by
  let f : b.obj (P.obj w) ⟶ b.obj (P.obj v) := yoneda.preimage (F.sec w ≫ Φ.map d ≫ e.hom)
  have hf : yoneda.map f = F.sec w ≫ Φ.map d ≫ e.hom := yoneda.map_preimage _
  have hd : Φ.map d ≫ p.app z = p.app (P.obj w) ≫ yoneda.map (b.map d) := p.naturality d
  have hfc : f ≫ b.map c = b.map d := yoneda.map_injective (by
    rw [yoneda.map_comp, F.map_point_base c e he, hf]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [hd, ← Category.assoc, F.over, Category.id_comp])
  obtain ⟨t, ⟨ht, htc⟩, htu⟩ := cart c d f hfc
  have hn : Φ.map t ≫ p.app (P.obj v) = p.app (P.obj w) ≫ yoneda.map (b.map t) := p.naturality t
  have hs : F.sec w ≫ Φ.map t = yoneda.map (b.map t) ≫ F.sec v := by
    refine mono c _ _ ?_ ?_
    · rw [Category.assoc, ← Φ.map_comp, htc, Category.assoc, he, ht, hf]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · rw [Category.assoc, hn, ← Category.assoc, F.over, Category.id_comp, Category.assoc, F.over,
        Category.comp_id]
  obtain ⟨a, ha, hau⟩ := F.lift t hs
  refine ⟨a, by simpa only [ha] using htc, fun a' ha' => hau a' (htu _ ⟨?_, ha'⟩)⟩
  exact yoneda.map_injective ((F.map_base_eq c e he a').trans (by rw [ha', hf]))

end HodgeAtoms.Stack
