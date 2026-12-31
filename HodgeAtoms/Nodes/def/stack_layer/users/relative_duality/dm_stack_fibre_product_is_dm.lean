module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_fibre_product_atlas_comparison
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale

/-!
# Fibre products of Deligne–Mumford stacks

The 2-fibre product of Deligne–Mumford stacks is again a Deligne–Mumford stack, over all
schemes of a universe, with no Noetherian or finite-presentation hypothesis.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The 2-fibre product of morphisms of Deligne–Mumford stacks is a Deligne–Mumford stack. -/
@[blueprint "dm_stack_fibre_product_is_dm"]
theorem dmStackFibreProduct_isDeligneMumford
    {X Y Z : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) :
    IsDeligneMumford (twoFibreProductStack f g) := by
  refine ⟨twoFibreProduct_isAlgebraicStack f g hX.isAlgebraicStack hY.isAlgebraicStack
    hZ.isAlgebraicStack, ?_⟩
  obtain ⟨U, u, huE, huS⟩ := hX.exists_etale_atlas
  obtain ⟨V, v, hvE, hvS⟩ := hZ.exists_etale_atlas
  -- `S` represents `h_U ×_Y h_V`, because maps from schemes to `Y` are representable.
  obtain ⟨R, -⟩ := (hY.isAlgebraicStack.diagonal U (u.vcomp f)).2.2 V (v.vcomp g)
  -- An étale atlas `h_W ⟶ S` of that algebraic space.
  obtain ⟨W, w, hwE, hwS⟩ := algebraicSpace_hasEtaleAtlas ⟨R.space, R.isAlgebraicSpace⟩
  -- The map `S ⟶ X ×_Y Z` is étale and surjective; compose it with the atlas of `S`.
  obtain ⟨c, -, -, hcE, hcS⟩ := twoFibreProduct_atlasComparison f g u v huE huS hvE hvS R
  exact ⟨W, w.vcomp c, compositionRepresentableEtale w c hwE hcE,
    compositionRepresentableSurjective w c hwE hwS hcS⟩

end HodgeAtoms.Stack
