module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.def.stack_layer.representable_with
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_chart_field_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- A separated finite-type Deligne–Mumford stack over a field has a
representably étale scheme chart at every point of its point space: some
scheme point maps to the given stack point. Step of
`cartesian_generic_fibre_antichain_chart_lift`. -/
@[blueprint "cartesian_chart_at_point"]
theorem cartesianChart_atPoint {K : Type u} [Field K]
    {S : StackOver (Spec (CommRingCat.of K))}
    (hS : IsDeligneMumford S.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack S)
    (η : dmFiniteTypeProperStacks.points S.X) :
    ∃ (UW : Scheme.{u}) (aW : StackInGroupoids.Hom (schemeStack UW) S.X) (uW : UW),
      IsRepresentableWith (HoldsViaSome @Etale) aW ∧
        StackPoints.ofScheme aW uW = η := by
  classical
  obtain ⟨U, p, _hUaff, _hUlft, hpEt, hpSurj⟩ :=
    exists_affine_etale_atlas S hS.1 hS.2.2
  obtain ⟨F, hF, r, hr⟩ := stack_chart_field_rep S hS η
  letI : Field F := hF
  obtain ⟨V, v, u, _hVaff, _hvEt, hrange, ⟨e⟩⟩ :=
    exists_affine_etale_lift_through_atlas p.left hpEt hpSurj r
      (IsLocalRing.closedPoint F)
  obtain ⟨w, hw⟩ := hrange
  have h1 : StackPoints.ofScheme ((HodgeAtoms.schemeStackMap u).vcomp p.left) w
      = StackPoints.ofScheme p.left (u w) := by
    rw [HodgeAtoms.schemeStackMap_def]
    exact StackPoints.ofScheme_precomp p.left u w
  have hm : Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.schemeStackMap v).vcomp r)
      ((HodgeAtoms.schemeStackMap u).vcomp p.left) := e.hom.as
  have h2 : StackPoints.ofScheme ((HodgeAtoms.schemeStackMap v).vcomp r) w
      = StackPoints.ofScheme ((HodgeAtoms.schemeStackMap u).vcomp p.left) w :=
    StackPoints.ofScheme_eq_of_modification hm w
  have h3 : StackPoints.ofScheme ((HodgeAtoms.schemeStackMap v).vcomp r) w
      = StackPoints.ofScheme r (v w) := by
    rw [HodgeAtoms.schemeStackMap_def]
    exact StackPoints.ofScheme_precomp r v w
  refine ⟨U.left, p.left, u w, hpEt, ?_⟩
  exact h1.symm.trans (h2.symm.trans (h3.trans (by rw [hw]; exact hr)))

end HodgeAtoms.Stack
