module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki

import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Restricting a representable étale chart along an open immersion that
sends generic point to generic point: the restricted chart is still
representable étale and its generic point still maps to the generic point
of `V`. Step of `genericChartPullbackCore`, packaging the chart assertions
once a shrunk chart and scheme pullback have been produced. -/
@[blueprint "generic_chart_pullback_restricted_chart"]
theorem genericChartPullbackRestrictedChart {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (V : IntegralClosedSubstack X)
    (U_V : Scheme.{u}) (hUV : IsIntegral U_V)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hgenU : closure {StackPoints.ofScheme aV (genericPoint U_V)} = Set.univ)
    (U_V' : Scheme.{u}) [IsIntegral U_V'] (iU : U_V' ⟶ U_V)
    [IsOpenImmersion iU]
    (hgeni : iU.base (genericPoint U_V') = genericPoint U_V) :
    IsRepresentableWith (HoldsViaSome @Etale)
        ((HodgeAtoms.schemeStackMap iU).vcomp aV) ∧
      closure {StackPoints.ofScheme ((HodgeAtoms.schemeStackMap iU).vcomp aV) (genericPoint U_V')} = Set.univ := by
  refine ⟨compositionRepresentableEtale _ _
    (schemeStackMap_openImmersion_representableEtale iU) haV, ?_⟩
  have hpt : StackPoints.ofScheme ((HodgeAtoms.schemeStackMap iU).vcomp aV)
        (genericPoint U_V') =
      StackPoints.ofScheme aV (genericPoint U_V) := by
    change StackPoints.ofScheme ((Pseudofunctor.ofPresheafMap (yoneda.map iU)).vcomp aV)
      (genericPoint U_V') = StackPoints.ofScheme aV (genericPoint U_V)
    rw [StackPoints.ofScheme_precomp, hgeni]
  rwa [hpt]

end HodgeAtoms.Stack
