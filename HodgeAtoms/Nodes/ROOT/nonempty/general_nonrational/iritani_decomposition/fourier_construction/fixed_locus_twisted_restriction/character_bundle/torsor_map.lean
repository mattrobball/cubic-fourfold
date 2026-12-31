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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_bundle.forget_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_bundle.change_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_bundle.change_iso_inv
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

/-- The torsor map obtained by whiskering the given natural equivariant map with the two
total-category identifications. -/
noncomputable def bigJFixed_characterBundleTorsorMap (ρ : T ⟶ T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) U(X,A).val).action)
    (φh : ∀ t : (stackActionQuotientSlicePresentation T X
        (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck,
      ((torsorTotalSpace T).obj
          ((stackActionQuotientSlicePresentation T X
            (A.restrictGroup (yonedaGrp.map ρ))).2.val.functor.obj t).base).X ⟶
      ((torsorTotalSpace T).obj
          ((Pseudofunctor.CoGrothendieck.map
              (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c) ⋙
            (stackActionQuotientSlicePresentation T X A).2.val.functor).obj t).base).X) :
    ∀ y : (stackActionQuotient T X (A.restrictGroup (yonedaGrp.map ρ))).X.toSchPseudofunctor.CoGrothendieck,
      ((sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S)))).obj
          ((Pseudofunctor.CoGrothendieck.map
            (stackActionQuotientForget T X (A.restrictGroup (yonedaGrp.map ρ))).left).obj y)).fiber.E ⟶
      ((sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S)))).obj
          ((Pseudofunctor.CoGrothendieck.map
            ((stackActionQuotientChangeGroupMap T ρ X A c).left ≫
              (stackActionQuotientForget T X A).left)).obj y)).fiber.E :=
  let i1 := bigJFixed_characterBundleForgetIso X (A.restrictGroup (yonedaGrp.map ρ))
  let i2 := bigJFixed_characterBundleChangeIso ρ X A c
  fun y => ((torsorTotalSpace T).map (i1.hom.app y)).hom ≫
    φh ((sliceExtensionTotalComparison
      (stackActionQuotientSlicePresentation T X (A.restrictGroup (yonedaGrp.map ρ))).1).obj y) ≫
    ((torsorTotalSpace T).map (i2.inv.app y)).hom

set_option backward.isDefEq.respectTransparency false in
/-- The torsor map lies over the base scheme: its composite with the projection to the
test scheme is the projection of the source classified torsor. -/
theorem bigJFixed_characterBundleTorsorMap_base (ρ : T ⟶ T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) U(X,A).val).action)
    (φh : ∀ t : (stackActionQuotientSlicePresentation T X
        (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck,
      ((torsorTotalSpace T).obj
          ((stackActionQuotientSlicePresentation T X
            (A.restrictGroup (yonedaGrp.map ρ))).2.val.functor.obj t).base).X ⟶
      ((torsorTotalSpace T).obj
          ((Pseudofunctor.CoGrothendieck.map
              (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c) ⋙
            (stackActionQuotientSlicePresentation T X A).2.val.functor).obj t).base).X)
    (hφbase : ∀ t : (stackActionQuotientSlicePresentation T X
        (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck,
      ∃ h : ((stackActionQuotientSlicePresentation T X
            (A.restrictGroup (yonedaGrp.map ρ))).2.val.functor.obj t).base.base =
          ((Pseudofunctor.CoGrothendieck.map
              (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c) ⋙
            (stackActionQuotientSlicePresentation T X A).2.val.functor).obj t).base.base,
        φh t ≫ ((Pseudofunctor.CoGrothendieck.map
              (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c) ⋙
            (stackActionQuotientSlicePresentation T X A).2.val.functor).obj t).base.fiber.π =
          ((stackActionQuotientSlicePresentation T X
            (A.restrictGroup (yonedaGrp.map ρ))).2.val.functor.obj t).base.fiber.π ≫
            eqToHom h)
    (y : (stackActionQuotient T X (A.restrictGroup (yonedaGrp.map ρ))).X.toSchPseudofunctor.CoGrothendieck) :
    (bigJFixed_characterBundleTorsorMap ρ X A c φh y).left ≫
        ((sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S)))).obj
          ((Pseudofunctor.CoGrothendieck.map
            ((stackActionQuotientChangeGroupMap T ρ X A c).left ≫
              (stackActionQuotientForget T X A).left)).obj y)).fiber.π.left ≫
        ((sliceExtensionTotalComparisonProjection (quotientSlice (T).X (Over.mk (𝟙 S)))).app
          ((Pseudofunctor.CoGrothendieck.map
            ((stackActionQuotientChangeGroupMap T ρ X A c).left ≫
              (stackActionQuotientForget T X A).left)).obj y)).hom =
      ((sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S)))).obj
          ((Pseudofunctor.CoGrothendieck.map
            (stackActionQuotientForget T X (A.restrictGroup (yonedaGrp.map ρ))).left).obj y)).fiber.π.left ≫
        ((sliceExtensionTotalComparisonProjection (quotientSlice (T).X (Over.mk (𝟙 S)))).app
          ((Pseudofunctor.CoGrothendieck.map
            (stackActionQuotientForget T X (A.restrictGroup (yonedaGrp.map ρ))).left).obj y)).hom := by
  obtain ⟨e1, he1⟩ := bigJFixed_characterBundleForgetIso_base X
    (A.restrictGroup (yonedaGrp.map ρ)) y
  obtain ⟨e2, he2⟩ := bigJFixed_characterBundleChangeIso_inv_base ρ X A c y
  obtain ⟨h_eq, hh⟩ := hφbase ((sliceExtensionTotalComparison
    (stackActionQuotientSlicePresentation T X (A.restrictGroup (yonedaGrp.map ρ))).1).obj y)
  obtain ⟨eα, hbα⟩ : ∃ e, ((sliceExtensionTotalComparisonProjection
      (quotientSlice (T).X (Over.mk (𝟙 S)))).app
      ((Pseudofunctor.CoGrothendieck.map
        (stackActionQuotientForget T X (A.restrictGroup (yonedaGrp.map ρ))).left).obj y)).hom =
      eqToHom e :=
    ⟨((Pseudofunctor.CoGrothendieck.map
        (stackActionQuotientForget T X (A.restrictGroup (yonedaGrp.map ρ))).left).obj y).fiber.2, rfl⟩
  obtain ⟨eβ, hbβ⟩ : ∃ e, ((sliceExtensionTotalComparisonProjection
      (quotientSlice (T).X (Over.mk (𝟙 S)))).app
      ((Pseudofunctor.CoGrothendieck.map
        ((stackActionQuotientChangeGroupMap T ρ X A c).left ≫
          (stackActionQuotientForget T X A).left)).obj y)).hom =
      eqToHom e :=
    ⟨((Pseudofunctor.CoGrothendieck.map
        ((stackActionQuotientChangeGroupMap T ρ X A c).left ≫
          (stackActionQuotientForget T X A).left)).obj y).fiber.2, rfl⟩
  have stepA := congrArg (fun f => f.left)
    (torsorTotalSpace_map_π ((bigJFixed_characterBundleForgetIso X
      (A.restrictGroup (yonedaGrp.map ρ))).hom.app y))
  have stepB := congrArg (fun f => f.left)
    (torsorTotalSpace_map_π ((bigJFixed_characterBundleChangeIso ρ X A c).inv.app y))
  have stepφ := congrArg (fun f => f.left) hh
  have heqhom : (eqToHom h_eq).left = eqToHom (congrArg Over.left h_eq) := by
    simp
  have he1' : ((bigJFixed_characterBundleForgetIso X
      (A.restrictGroup (yonedaGrp.map ρ))).hom.app y).base.left = eqToHom e1 := he1
  have he2' : ((bigJFixed_characterBundleChangeIso ρ X A c).inv.app y).base.left =
      eqToHom e2 := he2
  simp only [Over.comp_left] at stepA stepB stepφ
  rw [he1'] at stepA
  rw [he2'] at stepB
  rw [heqhom] at stepφ
  have sq := (CommSq.mk stepA).horiz_comp ((CommSq.mk stepφ).horiz_comp (CommSq.mk stepB))
  have h := sq.w_assoc (eqToHom eβ)
  simp only [eqToHom_trans] at h
  rw [hbβ, hbα]
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The torsor map is equivariant for the change of group map: the action of a group
element on a point of the source torsor maps to the action of its image under the
group map on the image point. -/
theorem bigJFixed_characterBundleTorsorMap_equivariant (ρ : T ⟶ T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) U(X,A).val).action)
    (φh : ∀ t : (stackActionQuotientSlicePresentation T X
        (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck,
      ((torsorTotalSpace T).obj
          ((stackActionQuotientSlicePresentation T X
            (A.restrictGroup (yonedaGrp.map ρ))).2.val.functor.obj t).base).X ⟶
      ((torsorTotalSpace T).obj
          ((Pseudofunctor.CoGrothendieck.map
              (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c) ⋙
            (stackActionQuotientSlicePresentation T X A).2.val.functor).obj t).base).X)
    (hφeq : ∀ (t : (stackActionQuotientSlicePresentation T X
        (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck) {V : Over S}
        (g : V ⟶ (T).X) (s : V ⟶ ((torsorTotalSpace T).obj
          ((stackActionQuotientSlicePresentation T X
            (A.restrictGroup (yonedaGrp.map ρ))).2.val.functor.obj t).base).X),
        (g • s) ≫ φh t = (g ≫ ρ.hom.hom) • (s ≫ φh t))
    (y : (stackActionQuotient T X (A.restrictGroup (yonedaGrp.map ρ))).X.toSchPseudofunctor.CoGrothendieck)
    {U : Over S} (t : U ⟶ (T).X)
    (q : U ⟶ ((sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S)))).obj
      ((Pseudofunctor.CoGrothendieck.map
        (stackActionQuotientForget T X (A.restrictGroup (yonedaGrp.map ρ))).left).obj y)).fiber.E) :
    (t • q) ≫ bigJFixed_characterBundleTorsorMap ρ X A c φh y =
      (t ≫ ρ.hom.hom) • (q ≫ bigJFixed_characterBundleTorsorMap ρ X A c φh y) := by
  let a := (torsorTotalSpace T).map ((bigJFixed_characterBundleForgetIso X
    (A.restrictGroup (yonedaGrp.map ρ))).hom.app y)
  let b := (torsorTotalSpace T).map ((bigJFixed_characterBundleChangeIso ρ X A c).inv.app y)
  let z := (sliceExtensionTotalComparison
    (stackActionQuotientSlicePresentation T X (A.restrictGroup (yonedaGrp.map ρ))).1).obj y
  change (t • q) ≫ a.hom ≫ φh z ≫ b.hom = (t ≫ ρ.hom.hom) • (q ≫ a.hom ≫ φh z ≫ b.hom)
  erw [← Category.assoc, IsModHom.map_smul a.hom t q, ← Category.assoc, hφeq z,
    IsModHom.map_smul b.hom]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The torsor map is natural in the test object. -/
theorem bigJFixed_characterBundleTorsorMap_natural (ρ : T ⟶ T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) U(X,A).val).action)
    (φh : ∀ t : (stackActionQuotientSlicePresentation T X
        (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck,
      ((torsorTotalSpace T).obj
          ((stackActionQuotientSlicePresentation T X
            (A.restrictGroup (yonedaGrp.map ρ))).2.val.functor.obj t).base).X ⟶
      ((torsorTotalSpace T).obj
          ((Pseudofunctor.CoGrothendieck.map
              (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c) ⋙
            (stackActionQuotientSlicePresentation T X A).2.val.functor).obj t).base).X)
    (hφnat : ∀ {t t' : (stackActionQuotientSlicePresentation T X
        (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck} (m : t ⟶ t'),
      ((torsorTotalSpace T).map
          (((stackActionQuotientSlicePresentation T X
            (A.restrictGroup (yonedaGrp.map ρ))).2.val.functor.map m).base)).hom ≫ φh t' =
        φh t ≫ ((torsorTotalSpace T).map
          (((Pseudofunctor.CoGrothendieck.map
              (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c) ⋙
            (stackActionQuotientSlicePresentation T X A).2.val.functor).map m).base)).hom)
    {y' y : (stackActionQuotient T X
      (A.restrictGroup (yonedaGrp.map ρ))).X.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    ((torsorTotalSpace T).map ((sliceExtensionTotalComparison
        (quotientSlice (T).X (Over.mk (𝟙 S)))).map
      ((Pseudofunctor.CoGrothendieck.map
        (stackActionQuotientForget T X (A.restrictGroup (yonedaGrp.map ρ))).left).map f))).hom ≫
        bigJFixed_characterBundleTorsorMap ρ X A c φh y =
      bigJFixed_characterBundleTorsorMap ρ X A c φh y' ≫
        ((torsorTotalSpace T).map ((sliceExtensionTotalComparison
          (quotientSlice (T).X (Over.mk (𝟙 S)))).map
        ((Pseudofunctor.CoGrothendieck.map
          ((stackActionQuotientChangeGroupMap T ρ X A c).left ≫
            (stackActionQuotientForget T X A).left)).map f))).hom := by
  have ha := congrArg (fun u => ((torsorTotalSpace T).map u).hom)
    ((bigJFixed_characterBundleForgetIso X (A.restrictGroup (yonedaGrp.map ρ))).hom.naturality f)
  have hb := congrArg (fun u => ((torsorTotalSpace T).map u).hom)
    ((bigJFixed_characterBundleChangeIso ρ X A c).inv.naturality f)
  have hc := hφnat ((sliceExtensionTotalComparison
    (stackActionQuotientSlicePresentation T X (A.restrictGroup (yonedaGrp.map ρ))).1).map f)
  have qcomp {x y z : Mod (Over S) (T).X} (a : x ⟶ y) (b : y ⟶ z) :
      (a ≫ b).hom = a.hom ≫ b.hom := rfl
  simp only [Functor.map_comp, qcomp] at ha hb
  exact ((CommSq.mk ha).vert_comp ((CommSq.mk hc).vert_comp (CommSq.mk hb))).w

end HodgeAtoms
