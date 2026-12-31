module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso

public section

open CategoryTheory

namespace HodgeAtoms.Cones

/-- A functor sends a commuting square with a three-arrow side and a two-arrow side to one. -/
theorem pullbackAssocCoherenceMapMerge
    {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {o0 o1 o2 o3 o4 : C}
    {a : o0 ⟶ o1} {b : o1 ⟶ o2} {c : o2 ⟶ o3} {d : o0 ⟶ o4} {e : o4 ⟶ o3}
    (h : a ≫ b ≫ c = d ≫ e) : F.map a ≫ F.map b ≫ F.map c = F.map d ≫ F.map e := by
  rw [← Functor.map_comp, ← Functor.map_comp, h, Functor.map_comp]

end HodgeAtoms.Cones
