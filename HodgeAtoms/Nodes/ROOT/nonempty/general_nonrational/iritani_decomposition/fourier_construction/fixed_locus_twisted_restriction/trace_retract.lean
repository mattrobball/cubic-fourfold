module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_source
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public section

open CategoryTheory
namespace HodgeAtoms.Stack

/-- A separating action on the coefficients gives the same splitting on
the trace complex. The resulting retraction is the specified map of
coefficients transported by the two realization isomorphisms. -/
theorem bigJFixed_trace_retract {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (R : C ⥤ D) [R.Additive]
    {A B : C} (p : A ⟶ B) (s : B ⟶ A) (hs : s ≫ p = 𝟙 B)
    (t : A ⟶ A) (hp : t ≫ p = p) (hi : s ≫ t = s)
    (ht : IsIso (t - 𝟙 A + p ≫ s))
    {X Y : D} (e : X ≅ R.obj A) (f : Y ≅ R.obj B)
    (u : X ⟶ X) (hu : u ≫ e.hom = e.hom ≫ R.map t) :
    ∃ L : Retract Y X, L.r = e.hom ≫ R.map p ≫ f.inv ∧
      L.i ≫ (u - 𝟙 X) = 0 ∧ (u - 𝟙 X) ≫ L.r = 0 ∧
      IsIso (u - 𝟙 X + L.r ≫ L.i) := by
  let L : Retract Y X := ⟨f.hom ≫ R.map s ≫ e.inv, e.hom ≫ R.map p ≫ f.inv, by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← R.map_comp_assoc, hs, R.map_id,
      Category.id_comp, Iso.hom_inv_id]⟩
  have h : e.inv ≫ u = R.map t ≫ e.inv := by
    rw [← cancel_mono e.hom, Category.assoc, hu, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨L,rfl,?_,?_,?_⟩
  · change (f.hom ≫ R.map s ≫ e.inv) ≫ (u - 𝟙 X) = 0
    rw [Preadditive.comp_sub, Category.comp_id, Category.assoc, Category.assoc, h,
      ← Category.assoc (R.map s), ← R.map_comp, hi, sub_self]
  · change (u - 𝟙 X) ≫ e.hom ≫ R.map p ≫ f.inv = 0
    rw [Preadditive.sub_comp, Category.id_comp, ← Category.assoc, hu, Category.assoc,
      ← Category.assoc (R.map t), ← R.map_comp, hp, sub_self]
  · have eq : u - 𝟙 X + L.r ≫ L.i = e.hom ≫ R.map (t - 𝟙 A + p ≫ s) ≫ e.inv := by
      simp only [L, R.map_add, R.map_sub, R.map_id, R.map_comp, Preadditive.add_comp,
        Preadditive.sub_comp, Preadditive.comp_add, Preadditive.comp_sub, Category.assoc,
        Iso.inv_hom_id_assoc, Category.id_comp, Iso.hom_inv_id]
      rw [← Category.assoc e.hom (R.map t), ← hu, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [eq]
    infer_instance

end HodgeAtoms.Stack
