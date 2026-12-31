module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.good_truncation_arrow.cycle_class

public section

set_option autoImplicit false

universe v u w v₂ u₂

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- For an adjunction `L ⊣ R`, a cycle in degree one of a complex in the target category
induces a cycle after applying `L` to a lift along `R`, and its derived cycle class agrees
with the expected composite. -/
theorem derivedCycleClass_of_adjunction
    {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
    {B : Type u₂} [Category.{v₂} B]
    (L : B ⥤ A) (R : A ⥤ B) (adj : L ⊣ R)
    (C : CochainComplex A ℤ) {W : A} {T : B}
    (p : W ⟶ C.X 1) (hp : p ≫ C.d 1 2 = 0)
    (t : T ⟶ R.obj W) (g : T ⟶ R.obj (C.X 1))
    (hg : g = t ≫ R.map p) :
    ∃ hx : (L.map g ≫ adj.counit.app (C.X 1)) ≫ C.d 1 2 = 0,
      derivedCycleClass C (L.map g ≫ adj.counit.app (C.X 1)) hx =
        L.map t ≫ adj.counit.app W ≫ derivedCycleClass C p hp := by
  have hfac : L.map g ≫ adj.counit.app (C.X 1) =
      L.map t ≫ adj.counit.app W ≫ p := by
    rw [hg, Functor.map_comp, Category.assoc, adj.counit_naturality p]
  have hx : (L.map g ≫ adj.counit.app (C.X 1)) ≫ C.d 1 2 = 0 := by
    rw [hfac]
    simp only [Category.assoc, hp, comp_zero]
  refine ⟨hx, ?_⟩
  have hx' : (L.map t ≫ adj.counit.app W ≫ p) ≫ C.d 1 2 = 0 := by
    simp only [Category.assoc, hp, comp_zero]
  have hstep : derivedCycleClass C (L.map g ≫ adj.counit.app (C.X 1)) hx =
      derivedCycleClass C (L.map t ≫ adj.counit.app W ≫ p) hx' := by
    rw [derivedCycleClass_eq, derivedCycleClass_eq, cycleClass_congr C hfac hx]
  rw [hstep, comp_derivedCycleClass, comp_derivedCycleClass]

end HodgeAtoms.Stack
