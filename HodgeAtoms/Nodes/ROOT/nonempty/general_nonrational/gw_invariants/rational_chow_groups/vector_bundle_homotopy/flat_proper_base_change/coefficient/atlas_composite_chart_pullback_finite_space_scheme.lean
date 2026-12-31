module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.AffineScheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.def.stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation
public import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A separated algebraic-space representation of the composite pullback that
is finite on some étale presentation over an affine chart is represented by a
scheme finite over that chart, with source projection matching. Step of
`atlas_composite_chart_pullback_finite_scheme_rep`. -/
@[blueprint "atlas_composite_chart_pullback_finite_space_scheme"]
theorem atlasCompositeChartPullbackFiniteSpaceScheme {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (H : Scheme.{u})
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (U2 : Scheme.{u}) (_hU2 : IsIntegral U2) (_hU2aff : IsAffine U2)
    (_hU2ne : Nonempty U2)
    (aV2 : StackInGroupoids.Hom (schemeStack U2) V.W.toStack)
    (R2 : SpaceRep (aH.vcomp q.left) aV2)
    (hSep : IsSeparatedHom R2.toBase)
    (hFin : HoldsViaSome @IsFinite R2.toBase) :
    ∃ (P : Scheme.{u}) (h0 : P ⟶ U2) (ρ0 : P ⟶ H)
      (e : yoneda.obj P ≅ R2.space),
      IsFinite h0 ∧
      yoneda.map h0 = e.hom ≫ R2.toBase ∧
      yoneda.map ρ0 = e.hom ≫ R2.toSource := by
  obtain ⟨P, h0, e, hfin, hep⟩ :=
    FiniteInertiaOfSeparated.finite_scheme_of_separated_finite_presentation
      R2.isAlgebraicSpace R2.toBase hSep hFin
  let ρ0 : P ⟶ H := yoneda.preimage (e.hom ≫ R2.toSource)
  refine ⟨P, h0, ρ0, e, hfin, hep.symm, ?_⟩
  exact yoneda.map_preimage (e.hom ≫ R2.toSource)

end HodgeAtoms.Stack
