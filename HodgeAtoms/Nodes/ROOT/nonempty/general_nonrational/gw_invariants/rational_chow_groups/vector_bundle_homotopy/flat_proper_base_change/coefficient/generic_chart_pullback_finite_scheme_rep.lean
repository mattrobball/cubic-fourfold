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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_to_base_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_finite_after_shrink
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Finiteness spreads: an algebraic-space representation of the pullback
over a neighbourhood `U'` of the generic point, proper and quasi-finite at
the generic point (finite generic fibre `Rgen`), is finite after shrinking
the neighbourhood further, and a finite algebraic space over a scheme is a
scheme. Step 2 of `genericChartPullbackSpreadSchemeRep`. -/
@[blueprint "generic_chart_pullback_finite_scheme_rep"]
theorem genericChartPullbackFiniteSchemeRep {K : Type u} [Field K]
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
    (hfinGen : IsFinite (yoneda.preimage (egen.hom ≫ Rgen.toBase)))
    (U' : Scheme.{u}) (hU' : IsIntegral U') (iU : U' ⟶ U_V)
    (aV' : StackInGroupoids.Hom (schemeStack U') V.W.toStack)
    (hiU : IsOpenImmersion iU) (hne' : Nonempty U')
    (hgen' : iU.base (genericPoint U') = genericPoint U_V)
    (hae' : aV' = (HodgeAtoms.schemeStackMap iU).vcomp aV)
    (R' : SpaceRep q.left aV') :
    ∃ (U'' : Scheme.{u}) (_ : IsIntegral U'') (i2 : U'' ⟶ U_V) (P : Scheme.{u})
      (R'' : SpaceRep q.left ((HodgeAtoms.schemeStackMap i2).vcomp aV))
      (e : yoneda.obj P ≅ R''.space),
      IsOpenImmersion i2 ∧ Nonempty U'' ∧
      i2.base (genericPoint U'') = genericPoint U_V ∧
      IsFinite (yoneda.preimage (e.hom ≫ R''.toBase)) := by
  obtain ⟨hRlft, hRqs, hRqc, hRsep⟩ :=
    genericChartPullbackToBaseProperties W V q hq U' aV' R'
  obtain ⟨U'', hint'', haff'', i2, R'', hi2, hne'', hgen'', hsep'', hfin''⟩ :=
    genericChartPullbackFiniteAfterShrink W V q hq U_V hUV hUVne aV Lf a Rgen Tgen
      egen hfinGen U' hU' iU aV' hiU hne' hgen' hae' R' hRlft hRqs hRqc hRsep
  haveI : IsAffine U'' := haff''
  obtain ⟨P, h0, e, hfin, hep⟩ :=
    HodgeAtoms.Stack.FiniteInertiaOfSeparated.finite_scheme_of_separated_finite_presentation
      R''.isAlgebraicSpace R''.toBase hsep'' hfin''
  refine ⟨U'', hint'', i2, P, R'', e, hi2, hne'', hgen'', ?_⟩
  rw [hep, yoneda.preimage_map]
  exact hfin

end HodgeAtoms.Stack
