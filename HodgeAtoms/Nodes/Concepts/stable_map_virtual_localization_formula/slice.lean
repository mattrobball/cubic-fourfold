module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
public import Mathlib.Data.Fintype.BigOperators
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_property.of_slice_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.precomp_equiv_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_precomp_equiv

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped BigOperators MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- For a stack over a scheme with finitely many connected components, each component
has an open-and-closed inclusion presented by an fppf slice stack over the base. -/
theorem exists_sliceComponent
    {S : Scheme.{0}} (X : StackOver S) [Finite (ConnectedComponents (StackPoints X.X))]
    (c : ConnectedComponents (StackPoints X.X)) :
    ∃ (F : FppfSliceStack S)
      (j : StackOver.Hom (StackOver.ofSlice F.val F.property.1 F.property.2) X),
      IsStackConnectedComponentInclusion j.left c := by
  obtain ⟨Z, hZ⟩ := exists_isStackConnectedComponentInclusion X.X c
  let W := Z.toStackOver X
  let i := Z.inclusionOver X
  have hi : IsStackConnectedComponentInclusion i.left c := hZ
  let F : FppfSliceStack S := ⟨W.sliceProperty.fullsubcategory,
    fun U => W.sliceProperty_isGroupoid U, W.sliceProperty_isStack⟩
  let V := StackOver.ofSlice F.val F.property.1 F.property.2
  obtain ⟨e, he⟩ := StackOver.ofSlice_sliceProperty_equiv W
  let j : StackOver.Hom V X :=
    @CategoryStruct.comp (Over (schemeStack S)) _ V.toOver W.toOver X.toOver e i
  refine ⟨F, j, isStackConnectedComponentInclusion_mk ?_ ?_ ?_⟩
  · exact representableOpenImmersion_vcomp_of_isFiberwiseEquiv e.left he i.left
      (isStackConnectedComponentInclusion_open hi)
  · exact Stack.IsClosedImmersion.precomp_fiberwiseEquiv e.left he i.left
      (isStackConnectedComponentInclusion_isClosedImmersion hi)
  · obtain ⟨g, _, ⟨eiso⟩, _⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
    have hge := stackPointsMap_comp_of_iso g.left e.left
      (Pseudofunctor.StrongTrans.id W.X.toSchPseudofunctor) eiso
    have hsurj := hge.trans (stackPointsMap_id W.X)
    have hsur : Function.Surjective (stackPointsMap e.left) :=
      fun y => ⟨stackPointsMap g.left y, congrFun hsurj y⟩
    have hji := stackPointsMap_comp_of_iso e.left i.left j.left (Iso.refl _)
    rw [← hji, Set.range_comp, Set.range_eq_univ.mpr hsur, Set.image_univ]
    exact isStackConnectedComponentInclusion_range_eq hi

end HodgeAtoms
