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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_inertia_trivial_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_inertia_spread_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.space_rep_of_trivial_inertia_pullback

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Spreading trivial inertia from the generic fibre: the 2-fibre product
of the proper `q` with the étale chart is a Deligne–Mumford stack proper
over `U_V` with finite (hence proper) inertia; its inertia is trivial over
every field extension of the residue field at the generic point because the
fibre over `Lf` is a finite scheme (the hypothesis `Rgen`), so the finite
nonidentity inertia over the residue field is empty, hence empty over every
extension, and triviality of inertia spreads over an open neighbourhood
since inertia is proper, so over that neighbourhood the pullback is
represented by an algebraic space. Step 1 of
`genericChartPullbackSpreadSchemeRep`. -/
@[blueprint "generic_chart_pullback_spread_space_rep"]
theorem genericChartPullbackSpreadSpaceRep {K : Type u} [Field K]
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
    ∃ (U' : Scheme.{u}) (_ : IsIntegral U') (iU : U' ⟶ U_V)
      (aV' : StackInGroupoids.Hom (schemeStack U') V.W.toStack),
      IsOpenImmersion iU ∧ Nonempty U' ∧
      iU.base (genericPoint U') = genericPoint U_V ∧
      aV' = (HodgeAtoms.schemeStackMap iU).vcomp aV ∧
      Nonempty (SpaceRep q.left aV') := by
  classical
  haveI := hUV
  obtain ⟨Ω, hΩ, htriv⟩ := genericChartPullbackInertiaSpreadOpen W V q hq U_V hUV
    hUVne aV haV
    (genericChartPullbackInertiaTrivialGeneric W V q hq U_V hUV hUVne aV haV Lf a
      Rgen Tgen egen hfinGen)
  haveI : Nonempty Ω.toScheme := ⟨⟨genericPoint U_V, hΩ⟩⟩
  refine ⟨Ω.toScheme, inferInstance, Ω.ι,
    (HodgeAtoms.schemeStackMap Ω.ι).vcomp aV, inferInstance, inferInstance, ?_, rfl, ?_⟩
  · have hΩcl : closure (Ω : Set U_V) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      have hy : y ∈ closure {(genericPoint U_V : U_V)} := by
        rw [genericPoint_closure]
        exact Set.mem_univ y
      exact closure_mono (Set.singleton_subset_iff.mpr hΩ) hy
    have hgen : IsGenericPoint (Ω.ι.base (genericPoint Ω.toScheme)) Set.univ := by
      have h := (genericPoint_spec Ω.toScheme).image Ω.ι.continuous
      rw [Set.image_univ, Scheme.Opens.range_ι, hΩcl] at h
      exact h
    exact hgen.eq (genericPoint_spec U_V)
  · exact spaceRepOfTrivialInertiaPullback W V q hq Ω.toScheme _ htriv

end HodgeAtoms.Stack
