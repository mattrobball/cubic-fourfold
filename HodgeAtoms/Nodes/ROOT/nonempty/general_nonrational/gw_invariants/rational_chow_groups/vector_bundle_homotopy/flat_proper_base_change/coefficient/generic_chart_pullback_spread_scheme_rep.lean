module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_spread_space_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_finite_scheme_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Spreading a finite scheme fibre at the generic point of a chart to a
scheme representation of the pullback over a neighbourhood of that generic
point. Route: the 2-fibre product of the proper `q` with the chart is a
Deligne-Mumford stack proper over `U_V` with finite inertia; its inertia is
trivial over the generic point because the fibre there is a finite scheme
(the hypothesis `Rgen`), and triviality of inertia spreads over an open
neighbourhood since inertia is proper, so over that neighbourhood the pullback
is represented by an algebraic space. That algebraic space is proper and
quasi-finite over the neighbourhood (finite generic fibre), hence finite
after shrinking further, and a finite algebraic space over a scheme is a
scheme. The resulting scheme `P` with `h0 : P ⟶ U_V'` finite (in particular
locally of finite type, quasi-separated and quasi-compact) and the chart map
`aW0` form the 2-Cartesian square by the universal property of the 2-fibre
product. Step of `genericChartPullbackCore`. -/
@[blueprint "generic_chart_pullback_spread_scheme_rep"]
theorem genericChartPullbackSpreadSchemeRep {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (U_V : Scheme.{u}) (hUV : IsIntegral U_V) (hUVne : Nonempty U_V)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (Lf : Type u) [Field Lf]
    (a : U_V.residueField (genericPoint U_V) →+* Lf)
    (Rgen : SpaceRep q.left
      (pointTrans V.W.toStack.toSchPseudofunctor (Spec (CommRingCat.of Lf))
        ((aV.app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
          (ULift.up (Discrete.mk
            (Spec.map (CommRingCat.ofHom a) ≫
              U_V.fromSpecResidueField (genericPoint U_V)))))))
    (Tgen : Scheme.{u}) (egen : yoneda.obj Tgen ≅ Rgen.space)
    (hfinGen : IsFinite (yoneda.preimage (egen.hom ≫ Rgen.toBase))) :
    ∃ (U_V' : Scheme.{u}) (_ : IsIntegral U_V') (iU : U_V' ⟶ U_V) (P : Scheme.{u})
      (h0 : P ⟶ U_V')
      (aW0 : StackInGroupoids.Hom (schemeStack P) W.W.toStack)
      (aV' : StackInGroupoids.Hom (schemeStack U_V') V.W.toStack),
      IsOpenImmersion iU ∧ Nonempty U_V' ∧
      iU.base (genericPoint U_V') = genericPoint U_V ∧
      aV' = (HodgeAtoms.schemeStackMap iU).vcomp aV ∧
      LocallyOfFiniteType h0 ∧ QuasiSeparated h0 ∧ QuasiCompact h0 ∧
      IsTwoCartesian aW0 (HodgeAtoms.schemeStackMap h0) q.left aV' := by
  classical
  obtain ⟨U', hint', iU, aV', hiU, hne', hgen', hae', ⟨R'⟩⟩ :=
    genericChartPullbackSpreadSpaceRep W V q hq U_V hUV hUVne aV haV
      Lf a Rgen Tgen egen hfinGen
  obtain ⟨U'', hint'', i2, P, R'', e, hi2, hne'', hgen'', hfin⟩ :=
    genericChartPullbackFiniteSchemeRep W V q hq U_V hUV hUVne aV haV
      Lf a Rgen Tgen egen hfinGen U' hint' iU aV' hiU hne' hgen' hae' R'
  haveI : IsFinite (yoneda.preimage (e.hom ≫ R''.toBase)) := hfin
  refine ⟨U'', hint'', i2, P, yoneda.preimage (e.hom ≫ R''.toBase),
    (HodgeAtoms.Stack.ofPresheafHom e.hom :
      (schemeStack P).toSchPseudofunctor ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R''.space) ≫
      R''.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left
        ((HodgeAtoms.schemeStackMap i2).vcomp aV),
    (HodgeAtoms.schemeStackMap i2).vcomp aV, hi2, hne'', hgen'', rfl,
    inferInstance, inferInstance, inferInstance, ?_⟩
  exact HodgeAtoms.Stack.spaceRep_isTwoCartesian q.left _ R'' e

end HodgeAtoms.Stack
