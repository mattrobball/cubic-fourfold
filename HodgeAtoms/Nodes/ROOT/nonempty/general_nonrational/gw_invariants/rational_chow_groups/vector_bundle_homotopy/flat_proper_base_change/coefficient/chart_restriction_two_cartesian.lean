module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki

import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_coarse_restrict_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Restricting a chart pullback square along an open immersion: given a
2-Cartesian square `aW0, h0, q, aV` over an étale chart `aV : U_V ⟶ V`
whose generic point maps to the generic point of `V`, factoring through
the coarse space via `sV ≫ jB`, an open immersion
`iU : U_V' ⟶ U_V`, and `U_W` the entire inverse image `P ×_{U_V} U_V'`
with projections `iW : U_W ⟶ P` and `h : U_W ⟶ U_V'` (a pullback square;
compatibility `h ≫ iU = iW ≫ h0` alone would only place `U_W` inside
that inverse image, and the restricted square need not be 2-Cartesian),
the restricted chart `aV'` (precomposition of `aV` with `iU`) is again
representable étale, the restricted square is 2-Cartesian, the coarse
factorisation transfers to `iU ≫ sV`, and if `iU` sends the generic
point of `U_V'` to the generic point of `U_V` then `aV'` still maps its
generic point to the generic point of `V`. Step of
`genericFiberPullbackFiniteChart_exists`. -/
@[blueprint "chart_restriction_two_cartesian"]
theorem chartRestrictionTwoCartesian {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (B : Scheme.{u})
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (U_V : Scheme.{u}) (hUV : IsIntegral U_V) (sV : U_V ⟶ B)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hcoarseV : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))))
    (hgenU : closure {StackPoints.ofScheme aV (genericPoint U_V)} = Set.univ)
    (P : Scheme.{u}) (h0 : P ⟶ U_V)
    (aW0 : StackInGroupoids.Hom (schemeStack P) W.W.toStack)
    (hcart0 : IsTwoCartesian aW0 (HodgeAtoms.schemeStackMap h0) q.left aV)
    (U_W U_V' : Scheme.{u}) [IsIntegral U_V'] (h : U_W ⟶ U_V')
    (iW : U_W ⟶ P) (iU : U_V' ⟶ U_V)
    [IsOpenImmersion iW] [IsOpenImmersion iU]
    (hpb : IsPullback iW h h0 iU)
    (hgenU' : iU.base (genericPoint U_V') = genericPoint U_V) :
    ∃ (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
      (aV' : StackInGroupoids.Hom (schemeStack U_V') V.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) aV' ∧
      IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV' ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (aV'.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (iU ≫ sV) ≫ jB))) ∧
      closure {StackPoints.ofScheme aV' (genericPoint U_V')} = Set.univ := by
  let aW := (schemeStackMap iW).vcomp aW0
  let aV' := (schemeStackMap iU).vcomp aV
  refine ⟨aW, aV', ?_, ?_, ?_, ?_⟩
  · exact compositionRepresentableEtale _ _ (schemeStackMap_openImmersion_representableEtale iU) haV
  · exact isTwoCartesian_paste_left hcart0 (schemePullbackIsTwoCartesian hpb) rfl rfl
  · exact genericChartCoarseRestrictMap V B jB U_V aV sV hcoarseV U_V' iU
  · have hpt : StackPoints.ofScheme aV' (genericPoint U_V') =
        StackPoints.ofScheme aV (genericPoint U_V) := by
      change StackPoints.ofScheme ((Pseudofunctor.ofPresheafMap (yoneda.map iU)).vcomp aV)
        (genericPoint U_V') = StackPoints.ofScheme aV (genericPoint U_V)
      rw [StackPoints.ofScheme_precomp, hgenU']
    rwa [hpt]

end HodgeAtoms.Stack
