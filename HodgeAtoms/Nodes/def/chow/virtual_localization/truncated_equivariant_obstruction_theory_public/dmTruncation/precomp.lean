module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_truncated_projection

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- The truncated pullback of a composite is the pullback of the first morphism followed by the
truncated pullback of the second. -/
theorem dmTruncatedPullback_precomp {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {E E' L : DerivedCategory (DifferentialStackModules X)} (f : E' ⟶ E)
    (φ : E ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L) :
    dmTruncatedPullback g hX hY (f ≫ φ) =
      (dmStackDerivedPullback g hX hY).map f ≫ dmTruncatedPullback g hX hY φ := by
  have := dmDerivedPullbackTruncatedProjection g hX hY L (-1)
  refine (cancel_mono (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE
    (-1)).map ((dmStackDerivedPullback g hX hY).map
      ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)))).mp ?_
  refine (dmTruncatedPullback_comp_map_truncGEπ g hX hY _).trans ?_
  rw [Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg _ (dmTruncatedPullback_comp_map_truncGEπ g hX hY φ).symm

/-- The truncated pullback of the zero morphism is zero. -/
theorem dmTruncatedPullback_zero {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (E L : DerivedCategory (DifferentialStackModules X)) :
    dmTruncatedPullback g hX hY
      (0 : E ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L) = 0 := by
  have := dmStackDerivedPullback_additive g hX hY
  have h := dmTruncatedPullback_precomp g hX hY (0 : E ⟶ E)
    (0 : E ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L)
  rw [zero_comp, Functor.map_zero, zero_comp] at h
  exact h

end HodgeAtoms
