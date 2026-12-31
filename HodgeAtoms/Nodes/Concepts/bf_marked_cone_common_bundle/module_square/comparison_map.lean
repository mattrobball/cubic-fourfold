module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso
public section
open CategoryTheory

namespace HodgeAtoms.Stack

/-- The comparison from a reindexed module to the second chart module. -/
@[blueprint "HodgeAtoms.Stack.markedChartComparisonMap"]
noncomputable def markedChartComparisonMap {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (β : F ≅ G) {M : C} {N : D} (q : F.obj M ≅ N) : G.obj M ⟶ N :=
  β.inv.app M ≫ q.hom

theorem markedChartComparisonMap_eq {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (β : F ≅ G) {M : C} {N : D} (q : F.obj M ≅ N) :
    markedChartComparisonMap β q = β.inv.app M ≫ q.hom := by
  unfold markedChartComparisonMap
  exact Eq.refl _

end HodgeAtoms.Stack
