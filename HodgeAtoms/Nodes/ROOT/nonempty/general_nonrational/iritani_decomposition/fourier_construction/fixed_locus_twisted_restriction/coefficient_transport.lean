module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trace_retract
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public section

open CategoryTheory
namespace HodgeAtoms.Stack

open Preadditive

/-- The differential acts in the reverse direction to the coefficient
linearization. Inverting it preserves separation, including after additive
pullback and the change of coefficient models. -/
theorem bigJFixed_coefficient_transport {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (L : C ⥤ D) [L.Additive]
    {A B : C} (p : A ⟶ B) (s : B ⟶ A) (hs : s ≫ p = 𝟙 B)
    (t : A ≅ A) (hp : t.inv ≫ p = p) (hi : s ≫ t.inv = s)
    (ht : IsIso (t.inv - 𝟙 A + p ≫ s))
    {X Y : D} (e : X ≅ L.obj A) (f : Y ≅ L.obj B)
    (u : X ⟶ X) (hu : u ≫ e.hom = e.hom ≫ L.map t.hom) :
    let q := e.hom ≫ L.map p ≫ f.inv
    ∃ r : Y ⟶ X, r ≫ q = 𝟙 Y ∧ u ≫ q = q ∧ r ≫ u = r ∧ IsIso (u - 𝟙 X + q ≫ r) := by
  have h : t.hom ≫ p = p := by rw [← cancel_epi t.inv, t.inv_hom_id_assoc, hp]
  have k : s ≫ t.hom = s := by rw [← cancel_mono t.inv, Category.assoc,
    t.hom_inv_id, Category.comp_id, hi]
  let a := p ≫ s + p ≫ s - 𝟙 A
  have ha : a ≫ a = 𝟙 A := by
    simp only [a, sub_comp, add_comp, comp_sub, comp_add, Category.id_comp, Category.comp_id,
      Category.assoc, reassoc_of% hs]
    abel
  haveI : IsIso a := ⟨a,ha,ha⟩
  have h' : IsIso (t.hom - 𝟙 A + p ≫ s) := by
    have z : t.hom - 𝟙 A + p ≫ s = (t.inv - 𝟙 A + p ≫ s) ≫ t.hom ≫ a := by
      simp only [a, add_comp, sub_comp, comp_sub, comp_add, Category.id_comp, Category.comp_id,
        Category.assoc, reassoc_of% h, reassoc_of% hp, reassoc_of% hs, k, t.inv_hom_id]
      abel
    rw [z]
    infer_instance
  obtain ⟨Q,hq,h₁,h₂,h₃⟩ := bigJFixed_trace_retract L p s hs t.hom h k h' e f u hu
  rw [comp_sub, Category.comp_id, sub_eq_zero] at h₁
  rw [sub_comp, Category.id_comp, sub_eq_zero] at h₂
  dsimp only
  rw [← hq]
  exact ⟨Q.i,Q.retract,h₂,h₁,h₃⟩

end HodgeAtoms.Stack
