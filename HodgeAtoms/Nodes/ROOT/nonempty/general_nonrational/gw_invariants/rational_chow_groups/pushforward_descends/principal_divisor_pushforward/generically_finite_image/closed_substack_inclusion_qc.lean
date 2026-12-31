module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_qc_inducing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_closed
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous

@[expose] public section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of `closedSubstack_inclusionOver_isProper`: intrinsic relative quasi-compactness of the
closed substack inclusion. For every scheme `T` and `t : h_T ⟶ X`, the 2-fibre product
`Z ×_X h_T` is represented by a closed subscheme of `T`, so its point map is a closed embedding
and preimages of quasi-compact opens are quasi-compact. -/
@[blueprint "generically_finite_image.closed_substack_inclusion_qc"]
theorem closedSubstack_inclusionOver_qc {B : Scheme.{u}} {X : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (Z : ClosedSubstack X.X)
    (hZ : IsDeligneMumford (Z.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (Z.toStackOver X)) :
    ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X.X)
        (V : Set (dmFiniteTypeProperStacks.points (schemeStack T))),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology _) V →
      @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) V →
      @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _)
        ((Classical.choose (points_map_continuous
          (X := twoFibreProductStack (Z.inclusionOver X).left t)
          (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (Z.inclusionOver X).left t))) ⁻¹' V) := by
  intro T t V hVopen hVcompact
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (twoFibreProductStack (Z.inclusionOver X).left t)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack T)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  have hInducing := closedSubstack_inclusionOver_qc_inducing hX Z hZ T t
  have hClosedRange := (closedSubstack_inclusionOver_closed hX Z hZ T t).isClosed_range
  exact hInducing.isCompact_preimage hClosedRange hVcompact

end HodgeAtoms.Stack
