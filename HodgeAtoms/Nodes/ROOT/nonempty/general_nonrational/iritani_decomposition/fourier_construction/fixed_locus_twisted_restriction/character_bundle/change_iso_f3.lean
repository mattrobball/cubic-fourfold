module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.change_group_line.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.change_group.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_action_diagram_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_bundle.forget_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_bundle.change_iso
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
local notation "U(" X "," A ")" => stackActionQuotientSliceStack T X A
set_option quotPrecheck false in

/-- The hom component of the fourth factor maps on the base scheme to an `eqToHom`. -/
theorem bigJFixed_characterBundleChangeIsoF3_hom_base (ρ : T ⟶ T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) U(X,A).val).action)
    (y : (stackActionQuotient T X (A.restrictGroup (yonedaGrp.map ρ))).X.toSchPseudofunctor.CoGrothendieck) :
    ∃ e, (Pseudofunctor.CoGrothendieck.forget (quotientSlice (T).X (Over.mk (𝟙 S))) ⋙ Over.forget S).map ((bigJFixed_characterBundleChangeIsoF3 ρ X A c).hom.app y) = eqToHom e := by
  obtain ⟨e, he⟩ := bigJFixed_characterBundleIso_hom_base_of_inv_base
    (stackActionQuotientSlicePresentationForgetIso T X A) (Pseudofunctor.CoGrothendieck.forget (quotientSlice (T).X (Over.mk (𝟙 S))) ⋙ Over.forget S)
    ((Pseudofunctor.CoGrothendieck.map
      (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c)).obj
      ((sliceExtensionTotalComparison
        (stackActionQuotientSlicePresentation T X
          (A.restrictGroup (yonedaGrp.map ρ))).1).obj y))
    (bigJFixed_characterBundlePresentationForgetIso_inv_base X A
      ((Pseudofunctor.CoGrothendieck.map
        (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c)).obj
        ((sliceExtensionTotalComparison
          (stackActionQuotientSlicePresentation T X
            (A.restrictGroup (yonedaGrp.map ρ))).1).obj y)))
  refine ⟨e, ?_⟩
  simp only [bigJFixed_characterBundleChangeIsoF3, CategoryTheory.Functor.isoWhiskerLeft_hom,
    CategoryTheory.Functor.whiskerLeft_app]
  exact he

end HodgeAtoms
