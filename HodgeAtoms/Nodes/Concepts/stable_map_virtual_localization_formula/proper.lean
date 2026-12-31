module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
public import Mathlib.Data.Fintype.BigOperators
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_immersion_points_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_unique_component_length_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient.of_subcone_charts.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped BigOperators MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- For separated finite-type Deligne–Mumford stacks over a scheme, a morphism
is proper if it is isomorphic to a closed immersion followed by a proper morphism. -/
theorem properDM_of_closed_comp
    {B : Scheme.{0}} {W X Y : StackOver B}
    (hW : IsSeparatedDMFiniteType W) (hX : IsSeparatedDMFiniteType X)
    (hY : IsSeparatedDMFiniteType Y) (i : StackOver.Hom W X)
    (p : StackOver.Hom X Y) (q : StackOver.Hom W Y)
    (hi : Stack.IsClosedImmersion i.left) (hp : IsProperMorphismDMStacks hX hY p)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := W.X.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (i.left.vcomp p.left) q.left) :
    IsProperMorphismDMStacks hW hY q := by
  apply IsProperMorphismDMStacks.of_isClosedMap hW hY q
  intro T t
  let idY : StackInGroupoids.Hom Y.X Y.X := 𝟙 Y.X.toSchPseudofunctor
  obtain ⟨L, ⟨eL⟩, hL⟩ := exists_isClosedImmersion_twoFibreProduct_comparison
    i.left hi idY (isClosedImmersion_id Y.X) q.left p.left
    ⟨(ρ_ (show W.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from q.left)) ≪≫ e.symm⟩ T t
  have h₁ := Stack.IsClosedImmersion.isClosedMap_points L hL (stackPointsMap L)
    (fun _ a x => stackPointsMap_pointOfScheme a L x)
  have h₂ := ((IsProperMorphismDMStacks.iff_stackPointsMap hX hY p).mp hp).2.2.2 T
    (t.vcomp idY)
  let W' := twoFibreProductStack q.left t
  let X' := twoFibreProductStack p.left (t.vcomp idY)
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W') :=
    dmFiniteTypeProperStacks.pointsTopology W'
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X') :=
    dmFiniteTypeProperStacks.pointsTopology X'
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack T)) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeStack T)
  have heq := stackPointsMap_comp_of_iso (X := W') (Y := X') (Z := schemeStack T) L
    (TauCeti.Stack.twoFiberProduct.snd p.left (t.vcomp idY))
    (TauCeti.Stack.twoFiberProduct.snd q.left t) eL
  rw [← heq]
  exact h₂.comp h₁

end HodgeAtoms
