module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import StacksFrontier.AlgebraicGeometry.Limits.CoproductSeparated

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Quasi-separated part of `atlasCompositeChartPullbackToBaseProperties`:
clause 3 of `IsProperMorphismDMStacks` gives a proper relative diagonal
of `q`; with `aH` representable étale the diagonal of the composite is
separated, so the projection of `R` is quasi-separated on an étale
presentation. -/
@[blueprint "atlas_composite_chart_pullback_to_base_qs"]
theorem atlasCompositeChartPullbackToBaseQs {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (H : Scheme.{u}) (hHaff : IsAffine H)
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (haH : IsRepresentableWith (HoldsViaSome @Etale) aH)
    (U_V0 : Scheme.{u})
    (aV0 : StackInGroupoids.Hom (schemeStack U_V0) V.W.toStack)
    (R : SpaceRep (aH.vcomp q.left) aV0) :
    HoldsViaSome @QuasiSeparated R.toBase := by
  -- Start from any étale presentation of the algebraic space `R.space`; it need not be
  -- separated, so refine it by the disjoint union of an affine open cover of its scheme.
  obtain ⟨U0, a0, ha0⟩ := R.isAlgebraicSpace.exists_etaleAtlas
  let 𝒰 := U0.affineCover
  let f : ∐ 𝒰.X ⟶ U0 := Limits.Sigma.desc 𝒰.f
  have : Etale f := by
    have : IsZariskiLocalAtSource @Etale.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{u})
    exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale.{u}) fun _ => inferInstance
  have : Surjective f := ⟨fun x => by
    obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
    exact ⟨Limits.Sigma.ι 𝒰.X i y, by simp [f, ← Scheme.Hom.comp_apply]⟩⟩
  -- The refined presentation `∐ 𝒰.X ⟶ U0 ⟶ R.space` is again an étale atlas.
  let π : EtalePresentation R.space := ⟨∐ 𝒰.X, yoneda.map f ≫ a0, ha0.yoneda_map_comp f⟩
  -- A disjoint union of affine schemes is separated, so every morphism out of it is separated,
  -- in particular quasi-separated.
  have : (∐ 𝒰.X).IsSeparated := Stacks.AlgebraicGeometry.isSeparated_sigma_of_isAffine 𝒰.X fun i => inferInstance
  exact (holdsViaSome_iff_exists _).2 ⟨π, inferInstance⟩

end HodgeAtoms.Stack
