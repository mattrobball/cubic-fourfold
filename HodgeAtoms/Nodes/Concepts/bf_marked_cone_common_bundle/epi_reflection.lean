module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.EpiMono

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- Detect epimorphisms through a faithful lift and a change of topology.
Only the unit at the lifted cokernel needs to be monic. -/
theorem epi_of_counit_square_cokernel
    {A C D : Type*} [Category A] [Abelian A] [Category C] [Category D]
    (N : A ⥤ C) [N.Faithful] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {X Y : A} (q : X ⟶ Y) {U V : D} (f : U ⟶ V) [Epi f]
    (a : R.obj U ⟶ N.obj X) (b : R.obj V ≅ N.obj Y)
    (sq : R.map f ≫ b.hom = a ≫ N.map q)
    (hu : Epi (adj.counit.app U)) (hv : IsIso (adj.counit.app V))
    (hc : Mono (adj.unit.app (N.obj (cokernel q)))) : Epi q := by
  have he : Epi (L.map (R.map f)) := by
    apply (epi_comp_iff_of_isIso _ (adj.counit.app V)).mp
    have h : L.map (R.map f) ≫ adj.counit.app V = adj.counit.app U ≫ f :=
      adj.counit.naturality f
    rw [h]
    infer_instance
  have hq : Epi (L.map (N.map q)) := by
    apply epi_of_epi_fac (f := L.map a) (h := L.map (R.map f) ≫ L.map b.hom)
    rw [← L.map_comp, ← L.map_comp, sq]
  apply Abelian.epi_of_cokernel_π_eq_zero
  apply N.map_injective
  apply (cancel_mono (adj.unit.app (N.obj (cokernel q)))).mp
  have eq : L.map (N.map (cokernel.π q)) = L.map (N.map (0 : Y ⟶ cokernel q)) := by
    apply (cancel_epi (L.map (N.map q))).mp
    rw [← L.map_comp, ← L.map_comp, ← N.map_comp, ← N.map_comp, cokernel.condition, comp_zero]
  exact (adj.unit.naturality (N.map (cokernel.π q))).trans
    ((congrArg (fun g => adj.unit.app (N.obj Y) ≫ R.map g) eq).trans
      (adj.unit.naturality (N.map (0 : Y ⟶ cokernel q))).symm)

end HodgeAtoms.Stack
