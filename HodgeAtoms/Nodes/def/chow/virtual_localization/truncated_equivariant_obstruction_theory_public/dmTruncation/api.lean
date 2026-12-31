module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- `dmTruncatedPullback` composed with the truncation of the pulled-back unit equals
the pulled-back `φ` composed with the unit. -/
theorem dmTruncatedPullback_comp_map_truncGEπ
    {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {E L : DerivedCategory (DifferentialStackModules X)}
    (φ : E ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L) :
    let pull := dmStackDerivedPullback g hX hY
    let trunc := (DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)
    dmTruncatedPullback g hX hY φ ≫ trunc.map (pull.map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) =
      pull.map φ ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ := by
  intro pull trunc
  haveI hcmp : IsIso (trunc.map (pull.map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L))) :=
    dmDerivedPullbackTruncatedProjection g hX hY L (-1)
  unfold dmTruncatedPullback
  dsimp only
  rw [← Category.assoc (pull.map φ), Category.assoc, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

end HodgeAtoms
