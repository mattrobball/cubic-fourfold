module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.change_group_line.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.change_group.api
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

/-- The hom natural transformation of the first factor is the `eqToIso` hom. -/
theorem bigJFixed_characterBundleChangeIsoF0_hom (ρ : T ⟶ T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) U(X,A).val).action) :
    (bigJFixed_characterBundleChangeIsoF0 ρ X A c).hom = ((eqToIso (congrArg (· ⋙ sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S))))
        (Pseudofunctor.CoGrothendieck.map_comp_eq
          (stackActionQuotientChangeGroupMap T ρ X A c).left
          (stackActionQuotientForget T X A).left)))).hom :=
  rfl

/-- The hom component of the first factor at a test object. -/
theorem bigJFixed_characterBundleChangeIsoF0_hom_app (ρ : T ⟶ T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) U(X,A).val).action)
    (y : (stackActionQuotient T X (A.restrictGroup (yonedaGrp.map ρ))).X.toSchPseudofunctor.CoGrothendieck) :
    (bigJFixed_characterBundleChangeIsoF0 ρ X A c).hom.app y = ((eqToIso (congrArg (· ⋙ sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S))))
        (Pseudofunctor.CoGrothendieck.map_comp_eq
          (stackActionQuotientChangeGroupMap T ρ X A c).left
          (stackActionQuotientForget T X A).left)))).hom.app y :=
  congrArg (fun t => t.app y) (bigJFixed_characterBundleChangeIsoF0_hom ρ X A c)

/-- The hom component of the first factor maps on the base scheme to an `eqToHom`. -/
theorem bigJFixed_characterBundleChangeIsoF0_hom_base (ρ : T ⟶ T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) U(X,A).val).action)
    (y : (stackActionQuotient T X (A.restrictGroup (yonedaGrp.map ρ))).X.toSchPseudofunctor.CoGrothendieck) :
    ∃ e, (Pseudofunctor.CoGrothendieck.forget (quotientSlice (T).X (Over.mk (𝟙 S))) ⋙ Over.forget S).map ((bigJFixed_characterBundleChangeIsoF0 ρ X A c).hom.app y) = eqToHom e := by
  obtain ⟨e, he⟩ := bigJFixed_characterBundleEqToIso_hom_base (congrArg
    (· ⋙ sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S))))
    (Pseudofunctor.CoGrothendieck.map_comp_eq
      (stackActionQuotientChangeGroupMap T ρ X A c).left
      (stackActionQuotientForget T X A).left)) (Pseudofunctor.CoGrothendieck.forget (quotientSlice (T).X (Over.mk (𝟙 S))) ⋙ Over.forget S) y
  refine ⟨e, ?_⟩
  calc (Pseudofunctor.CoGrothendieck.forget (quotientSlice (T).X (Over.mk (𝟙 S))) ⋙ Over.forget S).map ((bigJFixed_characterBundleChangeIsoF0 ρ X A c).hom.app y)
      = (Pseudofunctor.CoGrothendieck.forget (quotientSlice (T).X (Over.mk (𝟙 S))) ⋙ Over.forget S).map (((eqToIso (congrArg (· ⋙ sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S))))
        (Pseudofunctor.CoGrothendieck.map_comp_eq
          (stackActionQuotientChangeGroupMap T ρ X A c).left
          (stackActionQuotientForget T X A).left)))).hom.app y) :=
        congrArg (Pseudofunctor.CoGrothendieck.forget (quotientSlice (T).X (Over.mk (𝟙 S))) ⋙ Over.forget S).map (bigJFixed_characterBundleChangeIsoF0_hom_app ρ X A c y)
    _ = eqToHom e := he


end HodgeAtoms
