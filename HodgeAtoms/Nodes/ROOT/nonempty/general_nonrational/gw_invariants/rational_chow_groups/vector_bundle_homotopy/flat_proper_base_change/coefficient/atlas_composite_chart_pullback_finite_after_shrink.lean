module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.AffineScheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import HodgeAtoms.Nodes.def.stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_spread_space_rep
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_holds_finite_after_shrink
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.isSeparatedHom_after_shrink_of_finite_generic_scheme_rep

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- After shrinking the chart around its generic point, the representing
algebraic space of the composite pullback becomes separated and finite on
some étale presentation over an affine integral open. Step of
`atlas_composite_chart_pullback_finite_scheme_rep`. -/
@[blueprint "atlas_composite_chart_pullback_finite_after_shrink"]
theorem atlasCompositeChartPullbackFiniteAfterShrink {K : Type u} [Field K]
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
    ∃ (U2 : Scheme.{u}) (_ : IsIntegral U2) (_ : IsAffine U2) (i2 : U2 ⟶ U1)
      (aV2 : StackInGroupoids.Hom (schemeStack U2) V.W.toStack)
      (R2 : SpaceRep (aH.vcomp q.left) aV2),
      IsOpenImmersion i2 ∧ Nonempty U2 ∧
      i2.base (genericPoint U2) = genericPoint U1 ∧
      aV2 = (HodgeAtoms.schemeStackMap i2).vcomp aV1 ∧
      IsSeparatedHom R2.toBase ∧
      HoldsViaSome @IsFinite R2.toBase := by
  obtain ⟨U2, hU2int, hU2aff, i2, aV2, R2, hi2, hU2ne, hgen, haV2, hFin, _hQS2⟩ :=
    atlasCompositeChartPullbackHoldsFiniteAfterShrink W V q H aH U1 hU1 hU1ne aV1 R
      hRlft hRqs hRqc Lf a1 R1 T1 e1 hfin1
  obtain ⟨U3, hU3int, hU3aff, _i3, i31, aV3, R3, _hi3, hi31, _hfact, hU3ne, hgen3, haV3, hSep, hFin3⟩ :=
    isSeparatedHom_after_shrink_of_finite_generic_scheme_rep W V q H aH U1 hU1 aV1
      U2 hU2int hU2aff hU2ne i2 hi2 hgen aV2 haV2 R2 hFin Lf a1 R1 T1 e1 hfin1
  exact ⟨U3, hU3int, hU3aff, i31, aV3, R3, hi31, hU3ne, hgen3, haV3, hSep, hFin3⟩

end HodgeAtoms.Stack
