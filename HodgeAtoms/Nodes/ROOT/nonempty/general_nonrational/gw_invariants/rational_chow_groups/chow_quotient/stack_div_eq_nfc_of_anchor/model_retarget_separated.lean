module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.smooth_atlas_of_algebraic_space_smooth_surj
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated.isom_space_postcomp_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_diagonal.postcomp_space_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.proper_space_hom_comp_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.space_rep_postcomp_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.space_rep_postcomp_cartesian
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupSpaces.Separation

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A stack over `B` admitting a separated representable map over `B` to a separated
stack is separated. The map on relative Isom spaces is a closed immersion. -/
@[blueprint "stack_div_anchor_model_retarget_separated"]
theorem stackDivAnchorModelRetargetSeparated {B : Scheme.{u}} (𝒮 𝒯 : StackOver B)
    (f : StackOver.Hom 𝒮 𝒯)
    (hf : IsRepresentableWith IsSeparatedHom f.left)
    (h𝒯 : dmFiniteTypeProperStacks.IsSeparatedStack 𝒯) :
    dmFiniteTypeProperStacks.IsSeparatedStack 𝒮 := by
  obtain ⟨hAlg, hproper⟩ := (dmFiniteTypeProperStacks_isSeparated_iff 𝒯).mp h𝒯
  obtain ⟨hg, -, hrep⟩ := (isRepresentableWith_iff f.left).mp hf
  -- Pull back a smooth atlas of the target, then cover that space by a scheme.
  obtain ⟨V⟩ := hAlg.nonempty_smoothAtlas
  obtain ⟨W, -⟩ := hrep V.U V.map
  obtain ⟨A⟩ := smoothAtlas_of_algebraicSpace_smoothSurj (X := 𝒮.X) W.isAlgebraicSpace _
    (W.firstProjection_isRepresentableWith hg V.isSmooth)
    (W.firstProjection_isRepresentableWith hg V.isSurjective)
  refine (dmFiniteTypeProperStacks_isSeparated_iff 𝒮).mpr
    ⟨A.isAlgebraicStack 𝒮.X, fun T a b hab R => ?_⟩
  let a' : StackInGroupoids.Hom (schemeStack T) 𝒯.X := a.vcomp f.left
  let b' : StackInGroupoids.Hom (schemeStack T) 𝒯.X := b.vcomp f.left
  obtain ⟨R', -⟩ := ((isRepresentableWith_iff a').mp (hAlg.diagonal T a')).2.2 T b'
  have hp : IsProperHom R'.isomToBase := hproper T a' b' (by
    exact (f.str_app T _).trans (hab.trans (f.str_app T _).symm)) R'
  -- On full iso-comma spaces the map is a base change of a closed section.
  obtain ⟨P, hP⟩ := hrep T b'
  obtain ⟨m, hb, hs, hm⟩ := exists_spaceRep_isom_postcomp_map f.left R R'
  have hmB : m ≫ R'.toBase = R.toBase := hb
  have hmS : m ≫ R'.toSource = R.toSource := hs
  obtain ⟨q, hq⟩ := exists_spaceRep_postcomp_map a f.left b P R'
  obtain ⟨k, hkB, hk⟩ := spaceRep_postcomp_section f.left b P
  letI : (MorphismProperty.presheaf
      (@AlgebraicGeometry.IsClosedImmersion : MorphismProperty Scheme.{u})).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) _
  have hkcl : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion k :=
    MorphismProperty.of_isPullback (Stacks.CategoryTheory.Limits.isPullback_section_diagonal P.toBase k hkB)
      ((isSeparatedHom_iff _).mp hP)
  have hmcl : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion m :=
    MorphismProperty.of_isPullback
      (spaceRep_postcomp_cartesian f.left a b R R' P m q k hm hq hk).flip hkcl
  -- Restrict the closed immersion to the equalizers of the two T-coordinates.
  let i := equalizer.lift (equalizer.ι R.toSource R.toBase ≫ m)
    (show (equalizer.ι R.toSource R.toBase ≫ m) ≫ R'.toSource =
      (equalizer.ι R.toSource R.toBase ≫ m) ≫ R'.toBase by
        erw [Category.assoc, Category.assoc, hmS, hmB, equalizer.condition])
  have hi : i ≫ equalizer.ι R'.toSource R'.toBase =
      equalizer.ι R.toSource R.toBase ≫ m := equalizer.lift_ι _ _
  have hpb : IsPullback (equalizer.ι R.toSource R.toBase) i m
      (equalizer.ι R'.toSource R'.toBase) := by
    refine IsPullback.of_bot ?_ hi.symm (isPullback_equalizer_prod R'.toSource R'.toBase)
    erw [← Category.assoc, hi, Category.assoc, hmS, prod.comp_lift, hmS, hmB]
    exact isPullback_equalizer_prod _ _
  have hicl : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion i :=
    MorphismProperty.of_isPullback hpb hmcl
  have hX := relativeDiagonalTest_isomSpace_algebraic R
  have hY := relativeDiagonalTest_isomSpace_algebraic R'
  rw [R.isomSpace_eq] at hX
  rw [R'.isomSpace_eq] at hY
  rw [R'.isomToBase_eq] at hp
  have hcomp := isProperHom_comp_closedImmersion i _ hX hY hicl hp
  erw [← Category.assoc, hi, Category.assoc, hmB] at hcomp
  rw [R.isomToBase_eq]
  exact hcomp

end HodgeAtoms.Stack
