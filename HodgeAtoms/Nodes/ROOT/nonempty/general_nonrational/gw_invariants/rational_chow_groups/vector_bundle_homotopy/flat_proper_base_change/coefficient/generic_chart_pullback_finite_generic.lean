module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_finite_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_finite_generic_common

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The generic fibre of a scheme chart pullback is finite. Compare it with the finite fibre over the other field representative of the generic stack point after extension to a common field, and descend finiteness along this field extension. -/
@[blueprint "generic_chart_pullback_finite_generic"]
theorem genericChartPullbackFiniteGeneric {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (U_V : Scheme.{u}) (hUV : IsIntegral U_V) (hUVne : Nonempty U_V)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hgenU : closure {StackPoints.ofScheme aV (genericPoint U_V)} = Set.univ)
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ)
    (hrep : ∃ (R : SpaceRep q.left rV) (T : Scheme.{u})
        (e : yoneda.obj T ≅ R.space),
        IsFinite (yoneda.preimage (e.hom ≫ R.toBase)))
    (P : Scheme.{u}) (h0 : P ⟶ U_V)
    (aW0 : StackInGroupoids.Hom (schemeStack P) W.W.toStack)
    (hcart0 : IsTwoCartesian aW0 (HodgeAtoms.schemeStackMap h0) q.left aV) :
    IsFinite (Limits.pullback.snd h0 (U_V.fromSpecResidueField (genericPoint U_V))) := by
  obtain ⟨L, hL, a, b, T, f, hf, e, he⟩ :=
    genericChartPullbackFiniteGenericCommon W V q hq U_V hUV hUVne aV haV hgenU F rV hgen
      hrep P h0 aW0 hcart0
  letI := hL
  haveI := hf
  have hfinL : IsFinite (Limits.pullback.snd
      (Limits.pullback.snd h0 (U_V.fromSpecResidueField (genericPoint U_V)))
      (Spec.map (CommRingCat.ofHom a))) := by
    rw [← he]
    infer_instance
  exact genericChartPullbackFiniteDescent a
    (Limits.pullback.snd h0 (U_V.fromSpecResidueField (genericPoint U_V))) hfinL

end HodgeAtoms.Stack
