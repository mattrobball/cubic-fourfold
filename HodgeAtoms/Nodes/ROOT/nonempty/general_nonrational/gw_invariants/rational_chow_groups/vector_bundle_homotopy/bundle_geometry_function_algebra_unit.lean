module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.bundle_geometry_total_stack_geography

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

local notation "𝒪[" X "]" =>
  Stack.StackBigFlatSite.structureSheaf (StackInGroupoids.toSchPseudofunctor X)
    (StackInGroupoids.isGroupoid X)

/-- A right Kan extension of the structure sheaf along the projection has the compatible unit. -/
@[blueprint "bundle_geometry_function_algebra_unit"]
theorem bundleGeometry_functionAlgebraUnit {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (G : BundleTotalGeography X hX r E)
    (algebra : Sheaf ((forget X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology)
      CommRingCat.{u})
    (evaluate : (map G.proj).op ⋙ algebra.obj ⟶ 𝒪[G.total].obj)
    (hDirectImage : algebra.obj.IsRightKanExtension evaluate) :
    ∃ unit : 𝒪[X] ⟶ algebra,
      Functor.whiskerLeft (map G.proj).op unit.hom ≫ evaluate = 𝟙 (𝒪[G.total].obj) := by
  -- The restriction of `𝒪[X]` along `G.proj` is `𝒪[G.total]` (both are `forget ⋙ Γ`, and
  -- `CoGrothendieck.map_comp_forget` is `rfl`), so the identity is the datum `β` to lift.
  have := hDirectImage
  let η := algebra.obj.liftOfIsRightKanExtension evaluate 𝒪[X].obj (𝟙 (𝒪[G.total].obj))
  refine ⟨⟨η⟩, ?_⟩
  exact algebra.obj.liftOfIsRightKanExtension_fac evaluate 𝒪[X].obj (𝟙 (𝒪[G.total].obj))

end HodgeAtoms.Stack
