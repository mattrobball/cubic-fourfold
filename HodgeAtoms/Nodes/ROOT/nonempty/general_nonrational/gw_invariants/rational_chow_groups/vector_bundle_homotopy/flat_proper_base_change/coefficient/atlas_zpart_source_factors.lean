module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image

import HodgeAtoms.Nodes.Stack.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_fibre_point_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.strong_trans_iso_app_obj
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A finite scheme representation of the inverse-image chart `rAt` over the
generic point of `T` has source projection factoring through an open
`At0 ⊆ At` that contains the unique point of `A` over that generic point.
Step of `stack_flat_proper_atlas_zpart_hchart_pullback_mul`. -/
@[blueprint "atlas_zpart_source_factors_through_open"]
theorem atlasZPartSourceFactorsThroughOpen {B : Scheme.{u}} (X : StackOver B)
    (V : ClosedSubstack X.X) {At A : Scheme.{u}} (ιAt : At ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion ιAt]
    (rAt : StackInGroupoids.Hom (schemeStack At) V.toStack)
    (rA : StackInGroupoids.Hom (schemeStack A) X.X)
    (hsq : IsTwoCartesian rAt (HodgeAtoms.schemeStackMap ιAt)
      ((V.inclusionOver X).left) rA)
    {F : Type u} [Field F]
    (rT : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.toStack)
    (a : A)
    (haonly : ∀ a' : A, IsSubstackGenericPointImage X.X V
        (dmFiniteTypeProperStacks.pointOfScheme X.X A rA a') → a' = a)
    (hrTgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme V.toStack
          (Spec (CommRingCat.of F)) rT (IsLocalRing.closedPoint F)) Set.univ)
    (R : SpaceRep rAt rT) (TR : Scheme.{u}) (e : yoneda.obj TR ≅ R.space)
    {At0 : Scheme.{u}} (ιAt0 : At0 ⟶ At) [IsOpenImmersion ιAt0] (xAt0 : At0)
    (hxAt0 : ιAt.base (ιAt0.base xAt0) = a) :
    ∃ τH : TR ⟶ At0,
      τH ≫ ιAt0 = yoneda.preimage (e.hom ≫ R.toSource) := by
  classical
  let incl : StackInGroupoids.Hom V.toStack X.X := (V.inclusionOver X).left
  let hff := closedSubstack_inclusionOver_fullyFaithful X V
  let R' : SpaceRep (rAt.vcomp incl) (rT.vcomp incl) :=
    spaceRep_transport (Iso.refl _) (Iso.refl _) hff R
  have hsrc : R'.toSource = R.toSource := spaceRep_transport_toSource _ _ hff R
  set τ : TR ⟶ At := yoneda.preimage (e.hom ≫ R.toSource) with hτdef
  have hτmap : yoneda.map τ = e.hom ≫ R'.toSource := by
    rw [hτdef, yoneda.map_preimage, hsrc]
  have himg := flatProperAtlasFibrePointImage incl F (rT.vcomp incl) At rAt R' TR e τ hτmap
  obtain ⟨⟨_, _, _, P, k, l, hcomm, _⟩, hP, hk, hl⟩ := hsq
  change P = (schemeStack At).toSchPseudofunctor at hP
  subst P
  change HEq k rAt at hk
  change HEq l (HodgeAtoms.schemeStackMap ιAt) at hl
  cases eq_of_heq hk
  cases eq_of_heq hl
  have hτrange : Set.range τ ⊆ Set.range ιAt0 := by
    intro x hx
    obtain ⟨t, rfl⟩ := hx
    have hstack : StackPoints.ofScheme (rAt.vcomp incl) (τ t) =
        StackPoints.ofScheme (rT.vcomp incl) (IsLocalRing.closedPoint F) := by
      have hmap := himg t
      rw [stackPointsMap_ofScheme_comp] at hmap
      exact hmap
    have hcommPt : StackPoints.ofScheme (rAt.vcomp incl) (τ t) =
        StackPoints.ofScheme ((HodgeAtoms.schemeStackMap ιAt).vcomp rA) (τ t) := by
      rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj]
      obtain ⟨eobj⟩ := strongTrans_iso_app_obj hcomm
        (show ULift.{u + 1} (Discrete (At ⟶ At)) from ⟨⟨𝟙 At⟩⟩)
      exact coarseGenericPoint_eq_of_iso _ _ eobj (τ t)
    have hpre : StackPoints.ofScheme ((HodgeAtoms.schemeStackMap ιAt).vcomp rA) (τ t) =
        StackPoints.ofScheme rA (ιAt.base (τ t)) := by
      rw [HodgeAtoms.schemeStackMap_def]
      exact StackPoints.ofScheme_precomp rA ιAt (τ t)
    have hy : dmFiniteTypeProperStacks.pointOfScheme X.X A rA (ιAt.base (τ t)) =
        dmFiniteTypeProperStacks.pointOfScheme X.X (Spec (CommRingCat.of F))
          (rT.vcomp incl) (IsLocalRing.closedPoint F) := by
      rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme,
        ← hpre, ← hcommPt, hstack]
    have hgenimg : IsSubstackGenericPointImage X.X V
        (dmFiniteTypeProperStacks.pointOfScheme X.X A rA (ιAt.base (τ t))) := by
      refine ⟨Spec (CommRingCat.of F), rT, IsLocalRing.closedPoint F, hrTgen, ?_⟩
      exact hy.symm
    have hAeq : ιAt.base (τ t) = a := haonly _ hgenimg
    refine ⟨xAt0, ?_⟩
    apply (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding ιAt).injective
    rw [hxAt0]
    exact hAeq.symm
  exact ⟨IsOpenImmersion.lift ιAt0 τ hτrange,
    by simp [hτdef, IsOpenImmersion.lift_fac]⟩

set_option backward.isDefEq.respectTransparency false in
/-- A finite scheme representation of the inverse-image chart `rAt` over the
generic point of `T` has source projection factoring through an open
`At0 ⊆ At` that contains every point of `At` lying over that generic point.
Step of `stack_flat_proper_atlas_zpart_hchart_pullback_mul`. -/
@[blueprint "atlas_zpart_source_factors_through_open_cover"]
theorem atlasZPartSourceFactorsThroughOpenCover {B : Scheme.{u}} (X : StackOver B)
    (V : ClosedSubstack X.X) {At A : Scheme.{u}} (ιAt : At ⟶ A)
    (rAt : StackInGroupoids.Hom (schemeStack At) V.toStack)
    (rA : StackInGroupoids.Hom (schemeStack A) X.X)
    (hsq : IsTwoCartesian rAt (HodgeAtoms.schemeStackMap ιAt)
      ((V.inclusionOver X).left) rA)
    {F : Type u} [Field F]
    (rT : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.toStack)
    (hrTgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme V.toStack
          (Spec (CommRingCat.of F)) rT (IsLocalRing.closedPoint F)) Set.univ)
    (R : SpaceRep rAt rT) (TR : Scheme.{u}) (e : yoneda.obj TR ≅ R.space)
    {At0 : Scheme.{u}} (ιAt0 : At0 ⟶ At) [IsOpenImmersion ιAt0]
    (hcover : ∀ z : At, IsSubstackGenericPointImage X.X V
        (dmFiniteTypeProperStacks.pointOfScheme X.X At
          (rAt.vcomp ((V.inclusionOver X).left)) z) →
        z ∈ Set.range ιAt0.base) :
    ∃ τH : TR ⟶ At0,
      τH ≫ ιAt0 = yoneda.preimage (e.hom ≫ R.toSource) := by
  classical
  let incl : StackInGroupoids.Hom V.toStack X.X := (V.inclusionOver X).left
  let hff := closedSubstack_inclusionOver_fullyFaithful X V
  let R' : SpaceRep (rAt.vcomp incl) (rT.vcomp incl) :=
    spaceRep_transport (Iso.refl _) (Iso.refl _) hff R
  have hsrc : R'.toSource = R.toSource := spaceRep_transport_toSource _ _ hff R
  set τ : TR ⟶ At := yoneda.preimage (e.hom ≫ R.toSource) with hτdef
  have hτmap : yoneda.map τ = e.hom ≫ R'.toSource := by
    rw [hτdef, yoneda.map_preimage, hsrc]
  have himg := flatProperAtlasFibrePointImage incl F (rT.vcomp incl) At rAt R' TR e τ hτmap
  obtain ⟨⟨_, _, _, P, k, l, hcomm, _⟩, hP, hk, hl⟩ := hsq
  change P = (schemeStack At).toSchPseudofunctor at hP
  subst P
  change HEq k rAt at hk
  change HEq l (HodgeAtoms.schemeStackMap ιAt) at hl
  cases eq_of_heq hk
  cases eq_of_heq hl
  have hτrange : Set.range τ ⊆ Set.range ιAt0 := by
    intro x hx
    obtain ⟨t, rfl⟩ := hx
    have hstack : StackPoints.ofScheme (rAt.vcomp incl) (τ t) =
        StackPoints.ofScheme (rT.vcomp incl) (IsLocalRing.closedPoint F) := by
      have hmap := himg t
      rw [stackPointsMap_ofScheme_comp] at hmap
      exact hmap
    have hcommPt : StackPoints.ofScheme (rAt.vcomp incl) (τ t) =
        StackPoints.ofScheme ((HodgeAtoms.schemeStackMap ιAt).vcomp rA) (τ t) := by
      rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj]
      obtain ⟨eobj⟩ := strongTrans_iso_app_obj hcomm
        (show ULift.{u + 1} (Discrete (At ⟶ At)) from ⟨⟨𝟙 At⟩⟩)
      exact coarseGenericPoint_eq_of_iso _ _ eobj (τ t)
    have hpre : StackPoints.ofScheme ((HodgeAtoms.schemeStackMap ιAt).vcomp rA) (τ t) =
        StackPoints.ofScheme rA (ιAt.base (τ t)) := by
      rw [HodgeAtoms.schemeStackMap_def]
      exact StackPoints.ofScheme_precomp rA ιAt (τ t)
    have hy : dmFiniteTypeProperStacks.pointOfScheme X.X A rA (ιAt.base (τ t)) =
        dmFiniteTypeProperStacks.pointOfScheme X.X (Spec (CommRingCat.of F))
          (rT.vcomp incl) (IsLocalRing.closedPoint F) := by
      rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme,
        ← hpre, ← hcommPt, hstack]
    have hgenimg : IsSubstackGenericPointImage X.X V
        (dmFiniteTypeProperStacks.pointOfScheme X.X At (rAt.vcomp incl) (τ t)) := by
      have hpt : dmFiniteTypeProperStacks.pointOfScheme X.X At (rAt.vcomp incl) (τ t) =
          dmFiniteTypeProperStacks.pointOfScheme X.X A rA (ιAt.base (τ t)) := by
        rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme,
          hcommPt, hpre]
      rw [hpt]
      refine ⟨Spec (CommRingCat.of F), rT, IsLocalRing.closedPoint F, hrTgen, ?_⟩
      exact hy.symm
    exact hcover (τ t) hgenimg
  exact ⟨IsOpenImmersion.lift ιAt0 τ hτrange,
    by simp [hτdef, IsOpenImmersion.lift_fac]⟩

end HodgeAtoms.Stack
