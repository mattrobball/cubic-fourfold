module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_reduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_finite_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_generic_point_pair

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Scheme representing the pullback of a composite with an étale atlas
along an étale chart, after shrinking around the generic point, with
finite generic fibre: for a proper dense-image equal-dimensional
`q : W ⟶ V`, an affine integral scheme `H` with a representable étale
`aH : H ⟶ W` some generic point of which maps to the generic point of
`W`, such that the composite `aH ≫ q` has finite scheme fibre of
nonzero finite fibre degree over a generic field-valued point `rV` of
`V`, and a representable étale chart `aV0 : U_V0 ⟶ V` whose generic
point maps to the generic point of `V`, there is an open neighbourhood
`U1` of the generic point of `U_V0` such that the 2-fibre product of
`aH ≫ q` with the restricted chart is represented by a reduced scheme
`P` with a quasi-compact, locally finite type, quasi-separated map
`h0 : P ⟶ U1` and a projection `ρ0 : P ⟶ H`; the generic fibre of `h0`
is finite, and some point of `P` lies over the generic points of both
`U1` and `H` (the pair of generic points). Affineness of `H` is
essential, as in `atlasCompositeFinitePullbackChart_exists`, of which
this is the scheme-representation step before the finite neighbourhood
shrinking. -/
@[blueprint "atlas_composite_chart_pullback_scheme"]
theorem atlasCompositeChartPullbackScheme {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (hdim : W.dimension = V.dimension)
    (U_V0 : Scheme.{u}) (hUV0 : IsIntegral U_V0) (hUV0ne : Nonempty U_V0)
    (aV0 : StackInGroupoids.Hom (schemeStack U_V0) V.W.toStack)
    (haV0 : IsRepresentableWith (HoldsViaSome @Etale) aV0)
    (hgenU0 : closure {StackPoints.ofScheme aV0 (genericPoint U_V0)} = Set.univ)
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ)
    (H : Scheme.{u}) (hHint : IsIntegral H) (hHaff : IsAffine H)
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (haH : IsRepresentableWith (HoldsViaSome @Etale) aH)
    (hgenH : ∃ η : H, η ∈ genericPoints H ∧
      IsSubstackGenericPointImage S.X W.W
        (dmFiniteTypeProperStacks.pointOfScheme S.X H
          (aH.vcomp (W.W.inclusionOver S).left) η))
    (hrepH : ∃ (R : SpaceRep (aH.vcomp q.left) rV) (T : Scheme.{u})
      (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase)))
    (hdegH : finitePointFiberDegree (aH.vcomp q.left) rV ≠ 0) :
    ∃ (U1 : Scheme.{u}) (_ : IsIntegral U1) (i1 : U1 ⟶ U_V0) (P : Scheme.{u})
      (h0 : P ⟶ U1) (ρ0 : P ⟶ H)
      (aV1 : StackInGroupoids.Hom (schemeStack U1) V.W.toStack),
      IsOpenImmersion i1 ∧ Nonempty U1 ∧
      i1.base (genericPoint U1) = genericPoint U_V0 ∧
      aV1 = (HodgeAtoms.schemeStackMap i1).vcomp aV0 ∧
      IsRepresentableWith (HoldsViaSome @Etale) aV1 ∧
      closure {StackPoints.ofScheme aV1 (genericPoint U1)} = Set.univ ∧
      IsReduced P ∧ LocallyOfFiniteType h0 ∧ QuasiSeparated h0 ∧ QuasiCompact h0 ∧
      IsTwoCartesian (HodgeAtoms.schemeStackMap ρ0)
        (HodgeAtoms.schemeStackMap h0) (aH.vcomp q.left) aV1 ∧
      IsFinite (Limits.pullback.snd h0
        (U1.fromSpecResidueField (genericPoint U1))) ∧
      ∃ x : P, h0.base x = genericPoint U1 ∧ ρ0.base x = genericPoint H := by
  obtain ⟨U1, hint1, i1, P, h0, ρ0, aV1, hi1, hne1, hgeni1, haV1eq, haV1rep, hgen1,
    h0lft, h0qs, h0qc, hcart0⟩ :=
    atlasCompositeChartPullbackCore W V q hq hdense hdim U_V0 hUV0 hUV0ne aV0 haV0
      hgenU0 F rV hgen H hHint hHaff aH haH hgenH hrepH hdegH
  exact ⟨U1, hint1, i1, P, h0, ρ0, aV1, hi1, hne1, hgeni1, haV1eq, haV1rep, hgen1,
    atlasCompositeChartPullbackReduced W V q H hHint aH U1 aV1 haV1rep P h0 ρ0 hcart0,
    h0lft, h0qs, h0qc, hcart0,
    atlasCompositeChartPullbackFiniteGeneric W V q hq H aH U1 hint1 hne1 aV1 haV1rep
      hgen1 F rV hgen hrepH P h0 ρ0 hcart0,
    atlasCompositeChartPullbackGenericPointPair W V q hq hdense H hHint aH hgenH U1
      hint1 aV1 hgen1 P h0 ρ0 hcart0⟩

end HodgeAtoms.Stack
