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
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_finite_after_shrink
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_finite_space_scheme

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Finite scheme model of an algebraic-space representation after
shrinking: given an algebraic-space representation `R` of the 2-fibre
product of the composite `aH ≫ q` with a chart `aV1 : U1 ⟶ V`, locally of
finite type, quasi-separated and quasi-compact over `U1` on some étale
presentation, whose fibre over the generic point of `U1` read over `Lf`
is a finite scheme, after shrinking `U1` further around its generic point
the representing algebraic space is finite over the shrunk base, hence a
scheme `P` finite over `U2`; over the shrunk base the representation,
the scheme isomorphism `e : P ≅ R2.space` and the compatibilities of
`h0 : P ⟶ U2` and `ρ0 : P ⟶ H` with `R2.toBase` and `R2.toSource` hold.
Step 2 of `atlas_composite_chart_pullback_spread_scheme_rep`. -/
@[blueprint "atlas_composite_chart_pullback_finite_scheme_rep"]
theorem atlasCompositeChartPullbackFiniteSchemeRep {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (H : Scheme.{u})
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (U1 : Scheme.{u}) (hU1 : IsIntegral U1) (hU1ne : Nonempty U1)
    (aV1 : StackInGroupoids.Hom (schemeStack U1) V.W.toStack)
    (R : SpaceRep (aH.vcomp q.left) aV1)
    (hRlft : HoldsViaSome @LocallyOfFiniteType R.toBase)
    (hRqs : HoldsViaSome @QuasiSeparated R.toBase)
    (hRqc : HoldsViaSome @QuasiCompact R.toBase)
    (Lf : Type u) [Field Lf]
    (a1 : U1.residueField (genericPoint U1) →+* Lf)
    (R1 : SpaceRep (aH.vcomp q.left)
      (pointTrans V.W.toStack.toSchPseudofunctor (Spec (CommRingCat.of Lf))
        ((aV1.app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
          (ULift.up (Discrete.mk
            (Spec.map (CommRingCat.ofHom a1) ≫
              U1.fromSpecResidueField (genericPoint U1)))))))
    (T1 : Scheme.{u}) (e1 : yoneda.obj T1 ≅ R1.space)
    (hfin1 : IsFinite (yoneda.preimage (e1.hom ≫ R1.toBase))) :
    ∃ (U2 : Scheme.{u}) (_ : IsIntegral U2) (i2 : U2 ⟶ U1) (P : Scheme.{u})
      (h0 : P ⟶ U2) (ρ0 : P ⟶ H)
      (aV2 : StackInGroupoids.Hom (schemeStack U2) V.W.toStack)
      (R2 : SpaceRep (aH.vcomp q.left) aV2) (e : yoneda.obj P ≅ R2.space),
      IsOpenImmersion i2 ∧ Nonempty U2 ∧
      i2.base (genericPoint U2) = genericPoint U1 ∧
      aV2 = (HodgeAtoms.schemeStackMap i2).vcomp aV1 ∧
      IsFinite h0 ∧
      yoneda.map h0 = e.hom ≫ R2.toBase ∧
      yoneda.map ρ0 = e.hom ≫ R2.toSource := by
  obtain ⟨U2, hU2, hU2aff, i2, aV2, R2, hi2, hU2ne, hgen, haV2eq, hSep, hFin⟩ :=
    atlasCompositeChartPullbackFiniteAfterShrink W V q H aH U1 hU1 hU1ne aV1 R
      hRlft hRqs hRqc Lf a1 R1 T1 e1 hfin1
  obtain ⟨P, h0, ρ0, e, hfin, hh0, hρ0⟩ :=
    atlasCompositeChartPullbackFiniteSpaceScheme W V q H aH U2 hU2 hU2aff hU2ne aV2 R2
      hSep hFin
  exact ⟨U2, hU2, i2, P, h0, ρ0, aV2, R2, e, hi2, hU2ne, hgen, haV2eq, hfin, hh0, hρ0⟩

end HodgeAtoms.Stack
