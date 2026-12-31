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

import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.base_change_points_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.base_change_points_two_fibre_product_homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A closed component of a proper stack is absolutely proper. -/
theorem bigJFixed_proper_source {S : Scheme.{0}} {M X : StackOver S}
    (hM : IsSeparatedDMFiniteType M) (hp : dmFiniteTypeProperStacks.IsProperStack X)
    (i : StackOver.Hom M X) (hi : Stack.IsClosedImmersion i.left) :
    dmFiniteTypeProperStacks.IsProperStack M := by
  refine ⟨hM.2.2, hM.2.1, fun T => ?_⟩
  rcases T with ⟨T₀, ⟨⟩, fT⟩
  let T : Over S := Over.mk fT
  let MT := twoFibreProductStack M.toBase (schemeStackMap fT)
  have hMT_closed : @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology MT)
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack T.left))
      (stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{1, 0} M.toBase (schemeStackMap T.hom))) := by
    let idY : StackInGroupoids.Hom (schemeStack S) (schemeStack S) := 𝟙 (schemeStack S).toSchPseudofunctor
    let t := schemeStackMap fT
    obtain ⟨L, ⟨eL⟩, hL⟩ := exists_isClosedImmersion_twoFibreProduct_comparison
      i.left hi idY (isClosedImmersion_id (schemeStack S)) M.toBase X.toBase
      ⟨(ρ_ (show M.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor from M.toBase)) ≪≫
        eqToIso (Over.w i).symm⟩ T₀ t
    have h₁ := Stack.IsClosedImmersion.isClosedMap_points L hL (stackPointsMap L)
      (fun _ a x => stackPointsMap_pointOfScheme a L x)
    let w := t.vcomp idY
    have h₂ := universallyClosedStack_twoFibreProductSnd_isClosedMap hp.2.2 T₀ w
    have hchoose : Classical.choose (points_map_continuous
        (X := twoFibreProductStack X.toBase w) (Y := schemeStack T₀)
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} X.toBase w)) =
        stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{1, 0} X.toBase w) := by
      rw [pointsMaps_choose_eq]
      funext x
      induction x using Quot.ind with
      | _ p =>
        rw [stackPointsMap_mk]
        exact (Classical.choose_spec (stackPoints_map_continuous _)).2 p
    rw [hchoose] at h₂
    let X' := twoFibreProductStack X.toBase w
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points MT) :=
      dmFiniteTypeProperStacks.pointsTopology MT
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X') :=
      dmFiniteTypeProperStacks.pointsTopology X'
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack T₀)) :=
      dmFiniteTypeProperStacks.pointsTopology (schemeStack T₀)
    have heq := stackPointsMap_comp_of_iso (X := MT) (Y := X') (Z := schemeStack T₀) L
      (TauCeti.Stack.twoFiberProduct.snd X.toBase w)
      (TauCeti.Stack.twoFiberProduct.snd M.toBase t) eL
    exact (congrArg (@IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology MT)
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack T₀))) heq).mp (h₂.comp h₁)
  let : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack T.left)) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeStack T.left)
  let : TopologicalSpace (dmFiniteTypeProperStacks.points MT) :=
    dmFiniteTypeProperStacks.pointsTopology MT
  let : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace (AlgSpace.ofScheme.obj T₀))) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace (AlgSpace.ofScheme.obj T₀))
  let : TopologicalSpace (dmFiniteTypeProperStacks.baseChangePoints M T) :=
    dmFiniteTypeProperStacks.baseChangePointsTopology M T
  obtain ⟨eBC, hchoose, hcommBC⟩ := baseChangePoints_homeomorph_twoFibreProduct M T₀ fT
  let j := Classical.choose (points_space_agreement_homeomorph (AlgSpace.ofScheme.obj T₀))
  let jT := (isHomeomorph_stackPointsOfScheme_id T₀).homeomorph
  have hproj_eq : dmFiniteTypeProperStacks.baseChangePointsProjection M T =
      j.symm ∘ stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{1, 0} M.toBase (schemeStackMap fT)) ∘
        eBC := by
    funext z
    have h := congrFun hcommBC z
    rw [hchoose] at h
    have h1 := jT.symm.injective h
    exact (j.symm_apply_apply _).symm.trans (congrArg j.symm h1).symm
  change @IsClosedMap _ _ (dmFiniteTypeProperStacks.baseChangePointsTopology M T) _
    (dmFiniteTypeProperStacks.baseChangePointsProjection M T)
  rw [hproj_eq]
  exact j.symm.isClosedMap.comp (hMT_closed.comp eBC.isClosedMap)

end HodgeAtoms
