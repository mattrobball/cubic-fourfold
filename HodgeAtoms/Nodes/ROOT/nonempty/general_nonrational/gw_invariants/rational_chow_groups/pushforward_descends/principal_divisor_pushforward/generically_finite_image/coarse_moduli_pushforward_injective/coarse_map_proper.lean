module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_quasi_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A coarse map to a separated finite-type algebraic space over the field is proper. -/
@[blueprint "coarse_map_proper"]
theorem coarseMap_isProper {K : Type u} [Field K]
    {Z : StackOver (Spec (CommRingCat.of K))}
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (π : StackOver.Hom Z (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack Z hZ.1 hZ.2.1 hZ.2.2 M.left π.left) :
    IsProperMorphismDMStacks hZ hM π := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact coarseMap_quasiCompact hZ M hM π hCoarse
  · exact coarseMap_finiteType hZ M hM π hCoarse
  · have hDiag := Classical.choose_spec
      ((twoFibreProduct_universal.{u, u + 1} π.left π.left Z.X.toSchPseudofunctor).1
        (𝟙 _) (𝟙 _) (Iso.refl _))
    obtain ⟨eA, eB, he⟩ := hDiag
    rw [Iso.refl_hom, Category.comp_id] at he
    exact ⟨relativeStackDiagonal.{u, u + 1} π.left, eA, eB, he, coarseMap_separated hZ.2.1 M π⟩
  · refine fun T t => ?_
    convert coarseMap_universallyClosed Z hZ.1 hZ.2.1 hZ.2.2 M.left π.left hCoarse T t
    all_goals (first | rfl | exact heq_of_eq (pointsMaps_choose_eq _))

end HodgeAtoms.Stack
