module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Elementwise

open CategoryTheory
open CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

universe w

/-- Transport injectivity, surjectivity and exactness of an evaluated sequence of sheaves of
modules across an isomorphism of the middle term. -/
public theorem affineObstruction_transport_exact
    {C : Type w} [SmallCategory.{w} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}}
    {X Y Z Y' : SheafOfModules.{w} R} (t : Cᵒᵖ)
    (f : X ⟶ Y) (g : Y ⟶ Z) (e : Y' ≅ Y)
    (hf : Function.Injective (f.val.app t))
    (hg : Function.Surjective (g.val.app t))
    (hExact : Function.Exact (f.val.app t) (g.val.app t)) :
    Function.Injective ((f ≫ e.inv).val.app t) ∧
    Function.Surjective ((e.hom ≫ g).val.app t) ∧
    Function.Exact ((f ≫ e.inv).val.app t) ((e.hom ≫ g).val.app t) := by
  let i : Y'.val.obj t ≅ Y.val.obj t := (SheafOfModules.evaluation.{w} R t).mapIso e
  have he_hom : i.hom = e.hom.val.app t := by
    rw [Functor.mapIso_hom]
    rfl
  have he_inv : i.inv = e.inv.val.app t := by
    rw [Functor.mapIso_inv]
    rfl
  have hf_eval : ∀ x, (f ≫ e.inv).val.app t x = i.inv (f.val.app t x) := by
    intro x
    simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply,
      he_inv]
  have hg_eval : ∀ y, (e.hom ≫ g).val.app t y = g.val.app t (i.hom y) := by
    intro y
    simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply,
      he_hom]
  have hinj : Function.Injective ((f ≫ e.inv).val.app t) := by
    intro x y hxy
    apply hf
    have h := congrArg (fun z => i.hom z) hxy
    rw [hf_eval, hf_eval, Iso.inv_hom_id_apply i, Iso.inv_hom_id_apply i] at h
    exact h
  have hsurj : Function.Surjective ((e.hom ≫ g).val.app t) := by
    intro z
    obtain ⟨y, hy⟩ := hg z
    refine ⟨i.inv y, ?_⟩
    rw [hg_eval, Iso.inv_hom_id_apply, hy]
  have hexact : Function.Exact ((f ≫ e.inv).val.app t) ((e.hom ≫ g).val.app t) := by
    intro z
    constructor
    · intro hz
      rw [hg_eval] at hz
      obtain ⟨x, hx⟩ := (hExact (i.hom z)).mp hz
      refine ⟨x, ?_⟩
      rw [hf_eval, hx, Iso.hom_inv_id_apply]
    · rintro ⟨x, rfl⟩
      rw [hg_eval, hf_eval, Iso.inv_hom_id_apply]
      exact (hExact (f.val.app t x)).mpr ⟨x, rfl⟩
  exact ⟨hinj, hsurj, hexact⟩

end HodgeAtoms.Stack
