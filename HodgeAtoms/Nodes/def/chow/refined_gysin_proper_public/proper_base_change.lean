module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_snd_is_proper

/-!
# Base change of proper maps along a 2-Cartesian square
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- In a 2-Cartesian square of separated Deligne-Mumford stacks of finite type over a field, the
base change of a proper map is proper. -/
theorem isProperMorphismDMStacks_of_isTwoCartesian {K : Type u} [Field K]
    {X Y X' Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hX' : IsSeparatedDMFiniteType X') (hY' : IsSeparatedDMFiniteType Y')
    {p : StackOver.Hom X Y} (hp : IsProperMorphismDMStacks hX hY p)
    {g : StackOver.Hom Y' Y} {g' : StackOver.Hom X' X} {p' : StackOver.Hom X' Y'}
    (hsq : IsTwoCartesian g'.left p'.left p.left g.left) :
    IsProperMorphismDMStacks hX' hY' p' := by
  have hQ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct p g) :=
    twoFibreProduct_dmFiniteType hY' hY hX g p
  obtain ⟨e, he, ⟨ε⟩, -⟩ := isTwoCartesian_equiv_twoFibreProduct g p p' g' hsq
  have hs := twoFibreProductSnd_isProper_of_isTwoCartesian hY hY' hX g p hQ hp
  have he' := (equiv_isProper_flat_pureDimensionZero hX' hQ e he).1
  exact dmStacks_iso_transfer_proper hX' hY' ε
    (dmStackProperComposition hX' hQ hY' e (StackOver.twoFibreProductSnd p g) he' hs)

end HodgeAtoms.Stack
