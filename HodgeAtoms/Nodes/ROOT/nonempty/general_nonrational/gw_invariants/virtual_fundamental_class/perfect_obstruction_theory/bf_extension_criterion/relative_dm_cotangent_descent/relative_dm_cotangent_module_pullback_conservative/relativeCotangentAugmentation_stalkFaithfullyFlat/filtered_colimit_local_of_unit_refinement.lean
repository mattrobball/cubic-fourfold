module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

public section

namespace HodgeAtoms

open CategoryTheory Limits

universe w

/-- A map of filtered diagrams induces a local homomorphism if every element
mapping to a unit becomes a unit after refinement. -/
@[blueprint "filtered_colimit_local_of_unit_refinement"]
theorem isLocalHom_colimMap_of_unit_refinement {K : Type w} [SmallCategory K] [IsFiltered K]
    {A B : K ⥤ CommRingCat.{w}} (φ : A ⟶ B)
    (href : ∀ (i : K) (x : A.obj i), IsUnit ((φ.app i).hom x) →
      ∃ (j : K) (g : i ⟶ j), IsUnit ((A.map g).hom x)) :
    IsLocalHom (colimMap φ).hom := by
  apply IsLocalHom.mk
  intro x hx
  obtain ⟨i, a, rfl⟩ := Concrete.colimit_exists_rep A x
  have hu : IsUnit ((colimit.ι B i).hom ((φ.app i).hom a)) := by
    rw [← CommRingCat.comp_apply, ← ι_colimMap, CommRingCat.comp_apply]
    exact hx
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨j, g, b, hb⟩ := Concrete.exists_hom_ι_eq_of_isColimit B (colimit.isColimit B) z i
  have hb' : (colimit.ι B j).hom b = z := hb
  have heq : (colimit.ι B j).hom (((B.map g).hom ((φ.app i).hom a)) * b) =
      (colimit.ι B j).hom 1 := by
    rw [map_mul, map_one, hb', ← CommRingCat.comp_apply, colimit.w]
    exact hz
  obtain ⟨k, g', g'', h⟩ := (Concrete.colimit_rep_eq_iff_exists B (i := j) (j := j) _ _).mp heq
  rw [map_mul, map_one] at h
  have hu' : IsUnit ((φ.app k).hom ((A.map (g ≫ g')).hom a)) := by
    rw [← CommRingCat.comp_apply, φ.naturality, CommRingCat.comp_apply,
      B.map_comp, CommRingCat.comp_apply]
    exact isUnit_iff_exists_inv.mpr ⟨(B.map g').hom b, h⟩
  obtain ⟨l, f, hf⟩ := href k _ hu'
  have hv := hf.map (colimit.ι A l).hom
  rw [← CommRingCat.comp_apply, colimit.w, ← CommRingCat.comp_apply, colimit.w] at hv
  exact hv

end HodgeAtoms
