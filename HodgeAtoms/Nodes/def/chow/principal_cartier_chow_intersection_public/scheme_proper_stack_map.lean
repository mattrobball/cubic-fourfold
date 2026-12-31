module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.birational_cover.chow_cover.algebraic_space_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.birational_cover.chow_cover.proper_stack_morphism_general

/-! # The stack map of a proper map of schemes is proper -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A proper map of schemes is proper as a map of algebraic spaces. -/
private theorem isProperAlgSpaceMap_yoneda_map {Y Z : Scheme.{u}} (f : Y ⟶ Z) [hf : IsProper f] :
    IsProperAlgSpaceMap (X := AlgSpace.ofScheme.obj Y) (Y := AlgSpace.ofScheme.obj Z)
      (yoneda.map f) := by
  apply IsProperAlgSpaceMap.mk
  intro T g
  obtain ⟨g', rfl⟩ := yoneda.map_surjective g
  have hHom : IsProperHom (yoneda.map (Limits.pullback.snd f g')) :=
    (scheme_agreement (Limits.pullback.snd f g')).2.2.2.2.2.2.2.2.mpr inferInstance
  let e : Limits.pullback (yoneda.map f) (yoneda.map g') ≅ yoneda.obj (Limits.pullback f g') :=
    ((IsPullback.of_hasPullback f g').map yoneda).isoPullback.symm
  have he : e.hom ≫ yoneda.map (Limits.pullback.snd f g') =
      Limits.pullback.snd (yoneda.map f) (yoneda.map g') :=
    ((IsPullback.of_hasPullback f g').map yoneda).isoPullback_inv_snd
  exact (isProperHom_iff_of_iso e he).mpr hHom

/-- A proper map `φ : Y → Z` of schemes over `B` gives a proper map of the associated stacks. -/
theorem exists_properStackMap_of_isProper {B : Scheme.{u}} {Y Z : Over B} (φ : Y ⟶ Z)
    [IsProper φ.left]
    (hY : IsSeparatedDMFiniteType (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Y.hom))))
    (hZ : IsSeparatedDMFiniteType (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom)))) :
    ∃ j : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Y.hom)))
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))),
      j.left = schemeStackMap φ.left ∧ IsProperMorphismDMStacks hY hZ j := by
  let ψ : Over.mk (AlgSpace.ofScheme.map Y.hom) ⟶ Over.mk (AlgSpace.ofScheme.map Z.hom) :=
    Over.homMk (AlgSpace.ofScheme.map φ.left) (by
      change AlgSpace.ofScheme.map φ.left ≫ AlgSpace.ofScheme.map Z.hom = AlgSpace.ofScheme.map Y.hom
      rw [← Functor.map_comp, Over.w])
  obtain ⟨j, hj, hprop⟩ := properAlgSpaceMap_inducesProperStackMorphism_general _ _ hZ ψ
    (isProperAlgSpaceMap_yoneda_map φ.left)
  exact ⟨j, hj, hprop hY⟩

end HodgeAtoms.Stack
