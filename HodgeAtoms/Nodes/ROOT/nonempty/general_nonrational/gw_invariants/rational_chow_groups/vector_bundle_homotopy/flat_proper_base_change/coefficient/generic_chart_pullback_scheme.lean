module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_reduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_finite_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_generic_point

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Scheme representing the pullback along an étale chart after shrinking
around the generic point, with finite generic fibre: for proper
dense-image `q : W ⟶ V` and a representable étale chart `aV : U_V ⟶ V`
whose generic point maps to the generic point of `V`, there is an open
neighbourhood `U_V'` of the generic point of `U_V`, with `iU : U_V' ⟶ U_V`
sending generic point to generic point, such that the 2-fibre product
`W ×_V U_V'`, for the restricted chart `aV'`, is represented by a reduced
scheme `P` with a quasi-compact, locally finite type, quasi-separated map
`h0 : P ⟶ U_V'` (quasi-compactness from the intrinsic relative
quasi-compactness of the proper `q`); the generic fibre of `h0` is finite (transfer of the
finite scheme fibre over the generic field point `rV` along a common
field, via `finitePointFiberDegree_common_field` and its representation
variants) and nonempty (dense image). Only the shrunk chart is used:
the pullback over the whole given `U_V` need not be a scheme (root-stack
behaviour, Stacks Project Tag 04V8). Step of
`genericFiberPullbackFiniteChart_exists`, before shrinking further by
`finiteNeighborhoodSchemePackaging`. -/
@[blueprint "generic_chart_pullback_scheme"]
theorem genericChartPullbackScheme {K : Type u} [Field K]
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
    (U_V : Scheme.{u}) (hUV : IsIntegral U_V) (hUVne : Nonempty U_V)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hgenU : closure {StackPoints.ofScheme aV (genericPoint U_V)} = Set.univ)
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ)
    (hrep : ∃ (R : SpaceRep q.left rV) (T : Scheme.{u})
        (e : yoneda.obj T ≅ R.space),
        IsFinite (yoneda.preimage (e.hom ≫ R.toBase))) :
    ∃ (U_V' : Scheme.{u}) (_ : IsIntegral U_V') (iU : U_V' ⟶ U_V) (P : Scheme.{u})
      (h0 : P ⟶ U_V')
      (aW0 : StackInGroupoids.Hom (schemeStack P) W.W.toStack)
      (aV' : StackInGroupoids.Hom (schemeStack U_V') V.W.toStack),
      IsOpenImmersion iU ∧ Nonempty U_V' ∧
      iU.base (genericPoint U_V') = genericPoint U_V ∧
      aV' = (HodgeAtoms.schemeStackMap iU).vcomp aV ∧
      IsRepresentableWith (HoldsViaSome @Etale) aV' ∧
      closure {StackPoints.ofScheme aV' (genericPoint U_V')} = Set.univ ∧
      IsReduced P ∧ LocallyOfFiniteType h0 ∧ QuasiSeparated h0 ∧ QuasiCompact h0 ∧
      IsTwoCartesian aW0 (HodgeAtoms.schemeStackMap h0) q.left aV' ∧
      IsFinite (Limits.pullback.snd h0
        (U_V'.fromSpecResidueField (genericPoint U_V'))) ∧
      ∃ x : P, h0.base x = genericPoint U_V' := by
  obtain ⟨U', hint, i, P, h, aW, a', hi, hne, hgeni, hae, ha', hgena,
    hlf, hqs, hqc, hcart⟩ := genericChartPullbackCore W V q hq hdense U_V hUV hUVne aV haV
      hgenU F rV hgen hrep
  exact ⟨U', hint, i, P, h, aW, a', hi, hne, hgeni, hae, ha', hgena,
    genericChartPullbackReduced W V q U' hint a' ha' P h aW hcart, hlf, hqs, hqc, hcart,
    genericChartPullbackFiniteGeneric W V q hq U' hint hne a' ha' hgena F rV hgen
      hrep P h aW hcart,
    genericChartPullbackGenericPoint W V q hq hdense U' hint a' hgena P h aW hcart⟩

end HodgeAtoms.Stack
