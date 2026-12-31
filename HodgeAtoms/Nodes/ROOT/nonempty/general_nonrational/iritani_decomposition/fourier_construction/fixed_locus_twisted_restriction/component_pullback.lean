module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_split
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_gysin
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.mono_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.zero_section_closed.open_immersion_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_point_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

/-- The summand selected by the component of a glued object is the actual
two-fibre product with the ambient fixed component. -/
theorem bigJFixed_component_pullback {Q R F : StackOver S} (hR : IsSeparatedDMFiniteType R)
    (π : StackOver.Hom Q R) (c : ConnectedComponents (StackPoints R.X))
    (i : StackOver.Hom F R) (hi : IsStackConnectedComponentInclusion i.left c)
    (D : ClosedSubstack Q.X)
    (hD : ∀ (U : Scheme.{0}) (x : Q.X.toSchPseudofunctor.obj ⟨op U⟩),
      D.objects.prop ⟨op U⟩ x ↔ ∀ u : U,
        ConnectedComponents.mk (show StackPoints R.X from stackPointsMap π.left (StackPoints.ofObj x u)) = c)
    (ho : representableOpenImmersion Q.X.toSchPseudofunctor
      (D.toStackOver Q).X.toSchPseudofunctor (D.inclusionOver Q).left) :
    let j := D.inclusionOver Q
    ∃ q : StackOver.Hom (D.toStackOver Q) F,
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (q.left.vcomp i.left) (j.left.vcomp π.left)) ∧
      IsTwoCartesian q.left j.left i.left π.left := by
  intro j
  have o := isStackConnectedComponentInclusion_open hi
  have r := isStackConnectedComponentInclusion_range_eq hi
  let v : StackOver.Hom (D.toStackOver Q) R :=
    @CategoryStruct.comp (Over (schemeStack S)) _ _ _ _ j π
  have hv (x : StackPoints (D.toStackOver Q).X) :
      stackPointsMap v.left x ∈ Set.range (stackPointsMap i.left) := by
    rw [r]
    induction x using Quot.ind with
    | mk a =>
      obtain ⟨U,hU,y⟩ := a
      obtain ⟨u⟩ := (isSpecOfField_subsingleton hU).2
      have h := (hD U y.obj).mp y.property u
      change ConnectedComponents.mk (show StackPoints R.X from stackPointsMap v.left (StackPoints.mk ⟨U,hU,y⟩)) = c
      rw [← StackPoints.ofObj_eq_mk hU y u,stackPointsMap_ofObj_eq]
      rw [stackPointsMap_ofObj_eq] at h
      exact h
  obtain ⟨q,hq⟩ := exists_factor_closedImmersion i
    (isStackConnectedComponentInclusion_isClosedImmersion hi) v
    (exists_obj_of_points_mem_open hR v i.left o hv)
  refine ⟨q,hq,isTwoCartesian_of_fullyFaithful_sides _ _ _ _ hq
    (representableOpenImmersion_fibre_fullyFaithful _ ho)
    (representableOpenImmersion_fibre_fullyFaithful _ o) ?_⟩
  rintro U b x ⟨e⟩
  have hx : D.objects.prop ⟨op U⟩ x := by
    refine (hD U x).mpr fun z => ?_
    change stackPointsMap π.left (StackPoints.ofObj x z) ∈
      {p : StackPoints R.X | ConnectedComponents.mk p = c}
    apply (Set.ext_iff.mp r _).mp
    rw [stackPointsMap_ofObj_eq,← ofObj_eq_of_iso e z,← stackPointsMap_ofObj_eq]
    exact ⟨_,rfl⟩
  exact ⟨⟨x,hx⟩,⟨Iso.refl _⟩⟩
end HodgeAtoms
