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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_generic_fibre_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_spread_scheme_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_restricted_chart

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Core spread step for `atlasCompositeChartPullbackScheme`: here `W` and
`V` are integral closed substacks, and a representable étale chart means
representable by algebraic spaces with the étale property read on some
étale presentation. After
shrinking the étale chart `aV0 : U_V0 ⟶ V` around its generic point, the
2-fibre product of the composite `aH ≫ q` (with `aH : H ⟶ W` representable
étale from the affine integral scheme `H`, and `q : W ⟶ V` proper
dense-image equal-dimensional) with the restricted chart is represented
by a scheme `P` with a locally finite type, quasi-separated,
quasi-compact map `h0 : P ⟶ U1` and a projection `ρ0 : P ⟶ H`, forming a
2-Cartesian square over `aH ≫ q`. Route: the composite, with `H` affine,
is separated and quasi-compact of finite type over `V`; its fibre over a
generic field point of `V` is the given finite scheme (`hrepH`), which
transfers along a common field to a finite scheme fibre over the generic
point of `U_V0`; the descent then spreads scheme representability of the
pullback over a neighbourhood of that generic point, as in
`genericChartPullbackSpreadSchemeRep` for `q` itself, using that the
pullback stack (a base change of the scheme `H`) has trivial inertia over
the generic point where the fibre is a scheme and that triviality spreads
over an open neighbourhood, over which the resulting algebraic space is
finite after shrinking further and hence a scheme. Step of
`atlasCompositeChartPullbackScheme`. -/
@[blueprint "atlas_composite_chart_pullback_core"]
theorem atlasCompositeChartPullbackCore {K : Type u} [Field K]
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
      LocallyOfFiniteType h0 ∧ QuasiSeparated h0 ∧ QuasiCompact h0 ∧
      IsTwoCartesian (HodgeAtoms.schemeStackMap ρ0)
        (HodgeAtoms.schemeStackMap h0) (aH.vcomp q.left) aV1 := by
  classical
  obtain ⟨Lf, hLf, a, Rgen, Tgen, egen, hfinGen⟩ :=
    atlasCompositeChartPullbackGenericFibreRep W V q hq H aH U_V0 hUV0 hUV0ne aV0
      haV0 hgenU0 F rV hgen hrepH
  letI := hLf
  obtain ⟨U1, hint1, i1, P, h0, ρ0, aV1, hi1, hne1, hgeni1, haV1eq, hlf, hqs,
    hqc, hcart⟩ :=
    atlasCompositeChartPullbackSpreadSchemeRep W V q hq H hHint hHaff aH haH
      hgenH U_V0 hUV0 hUV0ne aV0 haV0 Lf a Rgen Tgen egen hfinGen
  haveI : IsIntegral U1 := hint1
  haveI : IsOpenImmersion i1 := hi1
  obtain ⟨het, hgen'⟩ :=
    genericChartPullbackRestrictedChart V U_V0 hUV0 aV0 haV0 hgenU0 U1 i1 hgeni1
  rw [← haV1eq] at het hgen'
  exact ⟨U1, hint1, i1, P, h0, ρ0, aV1, hi1, hne1, hgeni1, haV1eq, het, hgen',
    hlf, hqs, hqc, hcart⟩

end HodgeAtoms.Stack
