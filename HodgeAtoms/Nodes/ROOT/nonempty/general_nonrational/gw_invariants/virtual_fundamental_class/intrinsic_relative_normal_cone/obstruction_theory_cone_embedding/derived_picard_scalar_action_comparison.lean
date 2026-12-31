module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.picard_zero_data
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.comparesIntrinsicConeScalarAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.hasLinearPicardEquivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_over
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.linear_picard_site_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_quotient_linear_picard
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Comma.CardinalArrow
public import Mathlib.CategoryTheory.Preadditive.Comma

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

set_option cleanup.letToHave false in
/-- A pointed action is induced from the specified linear Picard structure,
which is linearly equivalent to the module quotient. -/
def ComparesDerivedPicardScalarActionWith
    {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    (d : Arrow (SheafOfModules.{1} (ringCatSheaf (FlatRing(site)))))
    {V : StackInGroupoids.{0}}
    {π : StackInGroupoids.Hom V (StackOver.ofSlice F hF hStk).X}
    (action : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X V π
      (StackOver.ofSlice F hF hStk).toBase)
    (P : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    (zeroP : PicardZeroData P)
    (model : V.toSchPseudofunctor.CoGrothendieck ≌ P.CoGrothendieck)
    (linearFlat : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) P) : Prop :=
    let O := FlatRing(site)
    let J := FlatTopology(F, site)
    let moduleLinear := (@moduleQuotient_linearPicard _ _ _ O _
      (fun _ => inferInstance)
      (fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _ (J.over U))
      _ _ d.hom).choose
    let Fbig := (F.comp (catULift.{1})).comp (catObjectULift.{2})
    let forgetBig := Pseudofunctor.CoGrothendieck.forget Fbig
    let Jbig := forgetBig.inducedTopology (Scheme.fppfTopology.over Base)
    let Rbase := (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj
    ∃ (eSite : Fbig.CoGrothendieck ≌ AsSmall.{1} F.CoGrothendieck)
      (hR : Presheaf.IsSheaf Jbig (forgetBig.op ⋙ Rbase))
      (rSite : forgetBig.op ⋙ Rbase ≅ eSite.functor.op ⋙ O.obj)
      (hSite : eSite.functor.inducedTopology J = Jbig),
      eSite.functor ⋙ AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F = forgetBig ∧
      let Pic := eSite.functor.op.toPseudofunctor.comp P
      MatchesPicardZero linearFlat zeroP ∧
      hasLinearPicardEquivalence linearFlat moduleLinear ∧
      let linearPicard :=
        (linearPicard_siteEquivalence eSite hSite ⟨_, hR⟩ O rSite P linearFlat).choose
      let projection := totalStackProj Pic
      ∃ nativeModel : V.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Pic).CoGrothendieck,
        Nonempty (nativeModel.functor ⋙ totalStackComparison (X := Fbig) Pic ⋙
          coGrothendieckPrecomp eSite.functor P ≅ model.functor) ∧
        Nonempty (nativeModel.functor ⋙ Pseudofunctor.CoGrothendieck.map projection ≅
          Pseudofunctor.CoGrothendieck.map π ⋙ sliceExtensionTotalComparison F ⋙
            AsSmall.up ⋙ eSite.inverse) ∧
        comparesIntrinsicConeScalarAction action linearPicard
          (sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ eSite.inverse) nativeModel

/-- A pointed action is modeled by the scalar action of a module Picard quotient
under a specified comparison between the stack and the total Picard category. -/
@[blueprint "derived_picard_scalar_action_comparison"]
def ComparesDerivedPicardScalarAction
    {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    (d : Arrow (SheafOfModules.{1} (ringCatSheaf (FlatRing(site)))))
    {V : StackInGroupoids.{0}}
    {π : StackInGroupoids.Hom V (StackOver.ofSlice F hF hStk).X}
    (action : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X V π
      (StackOver.ofSlice F hF hStk).toBase)
    (P : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    (zeroP : PicardZeroData P)
    (model : V.toSchPseudofunctor.CoGrothendieck ≌ P.CoGrothendieck) : Prop :=
  ∃ linearFlat : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) P,
    ComparesDerivedPicardScalarActionWith F hF hStk site d action P zeroP model linearFlat

/-- Step of `smooth_artin_base_cone_grading_assembly`: the derived Picard scalar
action comparison identifies the model projection with the slice-extension comparison
over the ambient projection. -/
@[blueprint "smooth_artin_model_over_pi"]
theorem smoothArtinModelOverPi {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    (d : Arrow (SheafOfModules.{1} (ringCatSheaf (FlatRing(site)))))
    {V : StackInGroupoids.{0}}
    {π π' : StackInGroupoids.Hom V (StackOver.ofSlice F hF hStk).X}
    (action : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X V π
      (StackOver.ofSlice F hF hStk).toBase)
    (P : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    (zeroP : PicardZeroData P)
    (model : V.toSchPseudofunctor.CoGrothendieck ≌ P.CoGrothendieck)
    (h : ComparesDerivedPicardScalarAction F hF hStk site d action P zeroP model)
    (hπ : π' = π) :
    Nonempty (model.functor ⋙ Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down ≅
      Pseudofunctor.CoGrothendieck.map π' ⋙ sliceExtensionTotalComparison F) := by
  unfold ComparesDerivedPicardScalarAction ComparesDerivedPicardScalarActionWith at h
  obtain ⟨linearFlat, eSite, hR, rSite, hSite, hforget, -, hlin, nativeModel, hiso1, hiso2, -⟩ :=
    h
  have hpre : coGrothendieckPrecomp eSite.functor P ⋙
        Pseudofunctor.CoGrothendieck.forget P =
      Pseudofunctor.CoGrothendieck.forget
          (eSite.functor.op.toPseudofunctor.comp P) ⋙ eSite.functor :=
    CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by
      simp [coGrothendieckPrecomp_map]
      show eSite.functor.map _ =
        CategoryTheory.eqToHom rfl ≫ eSite.functor.map _ ≫ CategoryTheory.eqToHom rfl
      simp)
  have hstep1 : model.functor ⋙ Pseudofunctor.CoGrothendieck.forget P ⋙
        AsSmall.down ≅
      nativeModel.functor ⋙
        totalStackComparison (eSite.functor.op.toPseudofunctor.comp P) ⋙
        coGrothendieckPrecomp eSite.functor P ⋙
          Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down :=
    NatIso.hcomp hiso1.some.symm (Iso.refl _)
  have hstep2 : nativeModel.functor ⋙
        totalStackComparison (eSite.functor.op.toPseudofunctor.comp P) ⋙
        coGrothendieckPrecomp eSite.functor P ⋙
          Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down ≅
      nativeModel.functor ⋙
        totalStackComparison (eSite.functor.op.toPseudofunctor.comp P) ⋙
        Pseudofunctor.CoGrothendieck.forget
          (eSite.functor.op.toPseudofunctor.comp P) ⋙
        eSite.functor ⋙ AsSmall.down :=
    NatIso.hcomp (Iso.refl nativeModel.functor)
      (NatIso.hcomp
        (Iso.refl (totalStackComparison (eSite.functor.op.toPseudofunctor.comp P)))
        (eqToIso (congrArg (· ⋙ AsSmall.down) hpre)))
  have hstep3 : nativeModel.functor ⋙
        totalStackComparison (eSite.functor.op.toPseudofunctor.comp P) ⋙
        Pseudofunctor.CoGrothendieck.forget
          (eSite.functor.op.toPseudofunctor.comp P) ⋙
        eSite.functor ⋙ AsSmall.down ≅
      nativeModel.functor ⋙
        Pseudofunctor.CoGrothendieck.map
          (totalStackProj (eSite.functor.op.toPseudofunctor.comp P)) ⋙
        eSite.functor ⋙ AsSmall.down :=
    eqToIso (congrArg (nativeModel.functor ⋙ ·)
      (congrArg (· ⋙ eSite.functor ⋙ AsSmall.down) (totalStackComparison_over _)))
  have hstep4 : nativeModel.functor ⋙
        Pseudofunctor.CoGrothendieck.map
          (totalStackProj (eSite.functor.op.toPseudofunctor.comp P)) ⋙
        eSite.functor ⋙ AsSmall.down ≅
      Pseudofunctor.CoGrothendieck.map π ⋙ sliceExtensionTotalComparison F ⋙
        AsSmall.up ⋙ eSite.inverse ⋙ eSite.functor ⋙ AsSmall.down :=
    NatIso.hcomp hiso2.some (Iso.refl (eSite.functor ⋙ AsSmall.down))
  have hstep5 : Pseudofunctor.CoGrothendieck.map π ⋙
        sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ eSite.inverse ⋙
        eSite.functor ⋙ AsSmall.down ≅
      Pseudofunctor.CoGrothendieck.map π ⋙ sliceExtensionTotalComparison F ⋙
        AsSmall.up ⋙ AsSmall.down :=
    NatIso.hcomp (Iso.refl (Pseudofunctor.CoGrothendieck.map π))
      (NatIso.hcomp (Iso.refl (sliceExtensionTotalComparison F))
        (NatIso.hcomp (Iso.refl AsSmall.up)
          (NatIso.hcomp eSite.counitIso (Iso.refl AsSmall.down))))
  have hupdown : AsSmall.up ⋙ AsSmall.down ≅ 𝟭 F.CoGrothendieck :=
    (AsSmall.equiv (C := F.CoGrothendieck)).unitIso.symm
  have hstep6 : Pseudofunctor.CoGrothendieck.map π ⋙
        sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ AsSmall.down ≅
      Pseudofunctor.CoGrothendieck.map π ⋙ sliceExtensionTotalComparison F :=
    NatIso.hcomp (Iso.refl (Pseudofunctor.CoGrothendieck.map π))
      (NatIso.hcomp (Iso.refl (sliceExtensionTotalComparison F))
        hupdown)
  refine ⟨?_⟩
  rw [hπ]
  exact hstep1 ≪≫ hstep2 ≪≫ hstep3 ≪≫ hstep4 ≪≫ hstep5 ≪≫ hstep6

end HodgeAtoms.Stack
