module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.change_group_line.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.api
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_triv_forget
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.change_group.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_action_diagram_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_bundle.forget_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_bundle.change_group_iso
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option quotPrecheck false in
local notation "L" χ:max => torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm χ
set_option quotPrecheck false in
local notation "P(" X "," A ")" => stackActionQuotientSlicePresentation T X A
set_option quotPrecheck false in
local notation "U(" X "," A ")" => stackActionQuotientSliceStack T X A
set_option quotPrecheck false in

/-- First factor of the change-of-group total identification: split the composite
pseudofunctor map along the change of group map. An abbrev so that its equation is
available by reducible unfolding in the factor files. -/
noncomputable abbrev bigJFixed_characterBundleChangeIsoF0 (ρ : T ⟶ T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) U(X,A).val).action) :
    Pseudofunctor.CoGrothendieck.map
        ((stackActionQuotientChangeGroupMap T ρ X A c).left ≫
          (stackActionQuotientForget T X A).left) ⋙
        sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S))) ≅
      (Pseudofunctor.CoGrothendieck.map
          (stackActionQuotientChangeGroupMap T ρ X A c).left ⋙
        Pseudofunctor.CoGrothendieck.map (stackActionQuotientForget T X A).left) ⋙
        sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S))) :=
  eqToIso (congrArg
    (· ⋙ sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S))))
    (Pseudofunctor.CoGrothendieck.map_comp_eq
      (stackActionQuotientChangeGroupMap T ρ X A c).left
      (stackActionQuotientForget T X A).left))

/-- Second factor of the change-of-group total identification: the forgetful comparison
whiskered by the change of group map. -/
noncomputable abbrev bigJFixed_characterBundleChangeIsoF1 (ρ : T ⟶ T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) U(X,A).val).action) :
    Pseudofunctor.CoGrothendieck.map
        (stackActionQuotientChangeGroupMap T ρ X A c).left ⋙
        (Pseudofunctor.CoGrothendieck.map (stackActionQuotientForget T X A).left ⋙
          sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S)))) ≅
      Pseudofunctor.CoGrothendieck.map
          (stackActionQuotientChangeGroupMap T ρ X A c).left ⋙
        (sliceExtensionTotalComparison
            (stackActionQuotientSlicePresentation T X A).1 ⋙
          Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget T X A)) :=
  CategoryTheory.Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map
    (stackActionQuotientChangeGroupMap T ρ X A c).left)
    (stackActionQuotientForgetComparison X A)

/-- Third factor of the change-of-group total identification: the change-of-group
comparison whiskered by the slice forgetful map. -/
noncomputable abbrev bigJFixed_characterBundleChangeIsoF2 (ρ : T ⟶ T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) U(X,A).val).action) :
    (Pseudofunctor.CoGrothendieck.map
          (stackActionQuotientChangeGroupMap T ρ X A c).left ⋙
        sliceExtensionTotalComparison (stackActionQuotientSliceStack T X A).val) ⋙
        Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget T X A) ≅
      (sliceExtensionTotalComparison
          (stackActionQuotientSlicePresentation T X (A.restrictGroup (yonedaGrp.map ρ))).1 ⋙
        Pseudofunctor.CoGrothendieck.map
          (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c)) ⋙
        Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget T X A) :=
  CategoryTheory.Functor.isoWhiskerRight (bigJFixed_characterBundleChangeGroupIso ρ X A c)
    (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget T X A))

/-- Fourth factor of the change-of-group total identification: the presentation
forgetful identification descended along the descent map. -/
noncomputable abbrev bigJFixed_characterBundleChangeIsoF3 (ρ : T ⟶ T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) U(X,A).val).action) :
    sliceExtensionTotalComparison
        (stackActionQuotientSlicePresentation T X (A.restrictGroup (yonedaGrp.map ρ))).1 ⋙
        (Pseudofunctor.CoGrothendieck.map
          (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c) ⋙
          Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget T X A)) ≅
      sliceExtensionTotalComparison
          (stackActionQuotientSlicePresentation T X (A.restrictGroup (yonedaGrp.map ρ))).1 ⋙
        (Pseudofunctor.CoGrothendieck.map
          (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c) ⋙
          (stackActionQuotientSlicePresentation T X A).2.val.functor ⋙
          Pseudofunctor.CoGrothendieck.forget
            (((torsorTotalSpace T).op ⋙ coherentEquivariantMapsFunctor T A).toPseudofunctor.comp
              (𝟭 Cat.{1, 1}).toPseudofunctor')) :=
  CategoryTheory.Functor.isoWhiskerLeft
    (sliceExtensionTotalComparison
      (stackActionQuotientSlicePresentation T X (A.restrictGroup (yonedaGrp.map ρ))).1)
    (CategoryTheory.Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map
      (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c))
      (stackActionQuotientSlicePresentationForgetIso T X A))

end HodgeAtoms
