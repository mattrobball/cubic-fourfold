module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_generic_fibre_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_spread_scheme_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_restricted_chart

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A proper map of integral closed substacks with finite generic fibre has a
scheme-represented pullback over an open neighbourhood of the generic point
of a representable étale scheme chart. This step constructs the chart and
the 2-Cartesian square. The reduction and fibre assertions are separate. -/
@[blueprint "generic_chart_pullback_core"]
theorem genericChartPullbackCore {K : Type u} [Field K]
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
      LocallyOfFiniteType h0 ∧ QuasiSeparated h0 ∧ QuasiCompact h0 ∧
      IsTwoCartesian aW0 (HodgeAtoms.schemeStackMap h0) q.left aV' := by
  classical
  obtain ⟨Lf, hLf, a, Rgen, Tgen, egen, hfinGen⟩ :=
    genericChartPullbackGenericFibreRep W V q hq U_V hUV hUVne aV haV hgenU F rV
      hgen hrep
  letI := hLf
  obtain ⟨U_V', hint, iU, P, h0, aW0, aV', hiU, hne, hgeni, hae, hlf, hqs, hqc,
    hcart⟩ :=
    genericChartPullbackSpreadSchemeRep W V q hq U_V hUV hUVne aV haV
      Lf a Rgen Tgen egen hfinGen
  haveI : IsIntegral U_V' := hint
  haveI : IsOpenImmersion iU := hiU
  obtain ⟨het, hgen'⟩ :=
    genericChartPullbackRestrictedChart V U_V hUV aV haV hgenU U_V' iU hgeni
  rw [← hae] at het hgen'
  exact ⟨U_V', hint, iU, P, h0, aW0, aV', hiU, hne, hgeni, hae, het, hgen', hlf,
    hqs, hqc, hcart⟩

end HodgeAtoms.Stack
