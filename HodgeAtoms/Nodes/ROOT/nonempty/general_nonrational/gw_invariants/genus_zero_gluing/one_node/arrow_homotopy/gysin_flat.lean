module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.closed_push
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper
import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.refinement_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.chow_proper_pushforward_iso_congr
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.equivalence_over
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».chow.refined_gysin.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_specialization
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_embed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.row_transport
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.cone_dimension_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {K : Type} [Field K]

/-- The inverse image of the whole closed substack is the whole closed substack. -/
theorem closedSubstack_top_inverseImage_eq {X Y : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom X Y) :
    (ClosedSubstack.top Y).inverseImage f = ClosedSubstack.top X := by
  apply ClosedSubstack.ext
  apply congrArg Pseudofunctor.ObjectProperty.mk
  funext T x
  apply propext
  change ((ClosedSubstack.top Y).inverseImage f).objects.prop T x ↔
    (ClosedSubstack.top X).objects.prop T x
  rw [ClosedSubstack.mem_inverseImage_iff, ClosedSubstack.top_objects_prop,
    ClosedSubstack.top_objects_prop]
  exact Iff.rfl

/-- Step 4 of the route: for the base change `q` of the inclusion of a closed substack
`V` along the first projection `Z ×_Y Y' → Z`, the proper pushforward of the fundamental
class of the top closed substack of the source is the fundamental class of the inverse
image of `V` in `Z ×_Y Y'`. -/
theorem chowProperPushforward_top_eq_inverseImage_fundamentalClass
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z)
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y) (V : ClosedSubstack Z.X)
    (hW₁ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct
      (show (V.toStackOver Z).toOver ⟶ Y.toOver from (V.inclusionOver Z) ≫ g) i))
    (q : StackOver.Hom (StackOver.twoFibreProduct
      (show (V.toStackOver Z).toOver ⟶ Y.toOver from (V.inclusionOver Z) ≫ g) i)
      (StackOver.twoFibreProduct g i))
    (hq : IsProperMorphismDMStacks hW₁ (twoFibreProduct_dmFiniteType hY' hY hZ i g) q)
    (hcart : IsTwoCartesian q.left
      (StackOver.twoFibreProductFst
        (show (V.toStackOver Z).toOver ⟶ Y.toOver from (V.inclusionOver Z) ≫ g) i).left
      (StackOver.twoFibreProductFst g i).left (V.inclusionOver Z).left)
    (d : ℤ) :
    chowProperPushforward K d hW₁ (twoFibreProduct_dmFiniteType hY' hY hZ i g) q hq
        (closedSubstackFundamentalChowClass (StackOver.twoFibreProduct
          (show (V.toStackOver Z).toOver ⟶ Y.toOver from (V.inclusionOver Z) ≫ g) i)
          hW₁ (ClosedSubstack.top _) d) =
      closedSubstackFundamentalChowClass (StackOver.twoFibreProduct g i)
        (twoFibreProduct_dmFiniteType hY' hY hZ i g)
        (V.inverseImage (StackOver.twoFibreProductFst g i).left) d := by
  classical
  have hVinv : IsSeparatedDMFiniteType
      ((V.inverseImage (StackOver.twoFibreProductFst g i).left).toStackOver
        (StackOver.twoFibreProduct g i)) :=
    isSeparatedDMFiniteType_closedSubstack _ (twoFibreProduct_dmFiniteType hY' hY hZ i g) _
  have hincl : IsProperMorphismDMStacks hVinv (twoFibreProduct_dmFiniteType hY' hY hZ i g)
      ((V.inverseImage (StackOver.twoFibreProductFst g i).left).inclusionOver
        (StackOver.twoFibreProduct g i)) :=
    closedSubstack_inclusionOver_isProper _ _ hVinv
  obtain ⟨ε, hεeq, ⟨mod, hmod⟩, -⟩ := exists_equiv_over_of_isTwoCartesian _ q _ _
    (isTwoCartesian_swap hcart)
    (cartier_inverseImage_lift_isTwoCartesian (StackOver.twoFibreProductFst g i) V)
  obtain ⟨hεprop, hεflat, hεpure⟩ :=
    equiv_isProper_flat_pureDimensionZero hW₁ hVinv ε hεeq
  have hεtop : chowProperPushforward K d hW₁ hVinv ε hεprop
        (closedSubstackFundamentalChowClass (StackOver.twoFibreProduct
          (show (V.toStackOver Z).toOver ⟶ Y.toOver from (V.inclusionOver Z) ≫ g) i)
          hW₁ (ClosedSubstack.top _) d) =
      closedSubstackFundamentalChowClass
        ((V.inverseImage (StackOver.twoFibreProductFst g i).left).toStackOver
          (StackOver.twoFibreProduct g i)) hVinv (ClosedSubstack.top _) d := by
    have h := chowProperPushforward_flatPullback_of_equiv hW₁ hVinv ε hεeq hεprop
      hεflat hεpure d
      (closedSubstackFundamentalChowClass _ hVinv (ClosedSubstack.top _) d)
    have hpull : rationalChowFlatPullback hW₁ hVinv ε hεflat 0 hεpure d
          (closedSubstackFundamentalChowClass _ hVinv (ClosedSubstack.top _) d) =
        closedSubstackFundamentalChowClass _ hW₁ (ClosedSubstack.top _)
          (d + ((0 : ℕ) : ℤ)) := by
      rw [rationalChowFlatPullback_closedSubstackFundamentalChowClass hW₁ hVinv ε hεflat
        hεpure (ClosedSubstack.top _)]
      exact congrArg (closedSubstackFundamentalChowClass _ hW₁ · (d + ((0 : ℕ) : ℤ)))
        (closedSubstack_top_inverseImage_eq ε.left)
    have hre : rationalChowReindex (Int.add_zero d)
          (closedSubstackFundamentalChowClass _ hW₁ (ClosedSubstack.top _)
            (d + ((0 : ℕ) : ℤ))) =
        closedSubstackFundamentalChowClass _ hW₁ (ClosedSubstack.top _) d :=
      closedSubstackFundamentalChowClass_reindex hW₁ _ _
    exact (congrArg (chowProperPushforward K d hW₁ hVinv ε hεprop) hre.symm).trans
      ((congrArg (fun y => chowProperPushforward K d hW₁ hVinv ε hεprop
        (rationalChowReindex (Int.add_zero d) y)) hpull.symm).trans h)
  have hcomp_proper := dmStackProperComposition hW₁ hVinv _ ε _ hεprop hincl
  let hεincl : StackOver.Hom (StackOver.twoFibreProduct
        (show (V.toStackOver Z).toOver ⟶ Y.toOver from (V.inclusionOver Z) ≫ g) i)
      (StackOver.twoFibreProduct g i) :=
    (show (StackOver.twoFibreProduct
        (show (V.toStackOver Z).toOver ⟶ Y.toOver from (V.inclusionOver Z) ≫ g) i).toOver ⟶
      (StackOver.twoFibreProduct g i).toOver from
      ε ≫ ((V.inverseImage (StackOver.twoFibreProductFst g i).left).inclusionOver
        (StackOver.twoFibreProduct g i)))
  have hiso := chowProperPushforward_iso_congr hW₁
    (twoFibreProduct_dmFiniteType hY' hY hZ i g) d hεincl q hcomp_proper hq
    (nonempty_iso_of_modification_isIso mod hmod)
  have hcomp := chowProperPushforward_of_comp_eq hW₁ hVinv
    (twoFibreProduct_dmFiniteType hY' hY hZ i g) d ε
    ((V.inverseImage (StackOver.twoFibreProductFst g i).left).inclusionOver
      (StackOver.twoFibreProduct g i)) hεincl rfl hεprop hincl hcomp_proper
    (closedSubstackFundamentalChowClass (StackOver.twoFibreProduct
      (show (V.toStackOver Z).toOver ⟶ Y.toOver from (V.inclusionOver Z) ≫ g) i)
      hW₁ (ClosedSubstack.top _) d)
  rw [← LinearMap.congr_fun hiso
    (closedSubstackFundamentalChowClass (StackOver.twoFibreProduct
      (show (V.toStackOver Z).toOver ⟶ Y.toOver from (V.inclusionOver Z) ≫ g) i)
      hW₁ (ClosedSubstack.top _) d), hcomp, hεtop]
  exact HodgeAtoms.bigJFixed_closed_push _ _ hVinv hincl d

set_option backward.isDefEq.respectTransparency false in
private theorem isFlatMorphismDMStacks_top_inclusionOver_vcomp_parameter {K : Type} [Field K]
    {Y' Y : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (i : StackOver.Hom Y' Y) (c : ℕ)
    (G : RefinedGysinGeometry i (𝟙 Y.toOver) c
      (twoFibreProduct_dmFiniteType hY' hY hY i (𝟙 Y.toOver))) :
    IsFlatMorphismDMStacks
      (((ClosedSubstack.top G.deformation.total.X).inclusionOver G.deformation.total).left.vcomp
        G.deformation.parameter) := by
  have hι : ∀ (Z : StackInGroupoids.{0}) [(ClosedSubstack.top Z).objects.IsClosedUnderMapObj]
      (b : LocallyDiscrete Scheme.{0}ᵒᵖ),
      (((ClosedSubstack.top Z).objects.ι).app b).toFunctor.IsEquivalence := by
    intro Z _ b
    show (((ClosedSubstack.top Z).objects.prop b).ι).IsEquivalence
    have hprop : (ClosedSubstack.top Z).objects.prop b = ⊤ :=
      congrFun (ClosedSubstack.top_objects_prop Z) b
    exact CategoryTheory.ObjectProperty.isEquivalence_ι hprop
  intro T t U p hpE hpS
  haveI : (ClosedSubstack.top G.deformation.total.X).objects.IsClosedUnderMapObj :=
    (ClosedSubstack.top G.deformation.total.X).isClosedUnderMapObj
  haveI : ∀ b, (((ClosedSubstack.top G.deformation.total.X).objects.ι).app b).toFunctor.IsEquivalence :=
    hι _
  let e := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
    (ClosedSubstack.top G.deformation.total.X).objects.ι
  let Φ : TauCeti.Stack.twoFiberProduct
      (((ClosedSubstack.top G.deformation.total.X).inclusionOver G.deformation.total).left.vcomp
        G.deformation.parameter) t ⟶
      TauCeti.Stack.twoFiberProduct G.deformation.parameter t :=
    TauCeti.Stack.twoFiberProduct.lift _ _
      (TauCeti.Stack.twoFiberProduct.fst _ _ ≫
        ((ClosedSubstack.top G.deformation.total.X).inclusionOver G.deformation.total).left)
      (TauCeti.Stack.twoFiberProduct.snd _ _)
      ((α_ _ _ _) ≪≫ TauCeti.Stack.twoFiberProduct.iso _ _)
  let Φinv : TauCeti.Stack.twoFiberProduct G.deformation.parameter t ⟶
      TauCeti.Stack.twoFiberProduct
        (((ClosedSubstack.top G.deformation.total.X).inclusionOver G.deformation.total).left.vcomp
          G.deformation.parameter) t :=
    TauCeti.Stack.twoFiberProduct.lift _ _
      (TauCeti.Stack.twoFiberProduct.fst _ _ ≫ e.inv)
      (TauCeti.Stack.twoFiberProduct.snd _ _)
      ((α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso _ (α_ _ _ _).symm ≪≫
        Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso e.counit _) ≪≫
        Bicategory.whiskerLeftIso _ (λ_ _) ≪≫ TauCeti.Stack.twoFiberProduct.iso _ _)
  have hcompApp : ∀ {F G H : SchPseudofunctor.{0}} (α : F ⟶ G) (β : G ⟶ H)
      (b : LocallyDiscrete Scheme.{0}ᵒᵖ),
      ((α.vcomp β).app b).toFunctor = (α.app b).toFunctor ⋙ (β.app b).toFunctor :=
    fun α β b => rfl
  have hΦ : ∀ b, (Φ.app b).toFunctor.IsEquivalence := by
    intro b
    refine (CategoryTheory.Equivalence.mk (Φ.app b).toFunctor (Φinv.app b).toFunctor
      (NatIso.ofComponents (fun k => ?_) (fun φ => ?_))
      (NatIso.ofComponents (fun k => ?_) (fun φ => ?_))).isEquivalence_functor
    · exact CategoryTheory.Limits.CategoricalPullback.mkIso
        (((ClosedSubstack.top G.deformation.total.X).objects.ι.app b).toFunctor.asEquivalence.unitIso.app k.fst)
        (Iso.refl _)
        (by simp only [Φ, Φinv, LocallyDiscrete.mk_as, CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.id_obj, CategoryTheory.Iso.refl_hom, CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]; show (G.deformation.parameter.app b).toFunctor.map (((ClosedSubstack.top G.deformation.total.X).objects.ι.app b).toFunctor.map (((ClosedSubstack.top G.deformation.total.X).objects.ι.app b).toFunctor.asEquivalence.unitIso.hom.app k.fst)) ≫ (G.deformation.parameter.app b).toFunctor.map (((ClosedSubstack.top G.deformation.total.X).objects.ι.app b).toFunctor.asEquivalence.counitIso.hom.app (((ClosedSubstack.top G.deformation.total.X).objects.ι.app b).toFunctor.obj k.fst)) ≫ k.iso.hom = k.iso.hom; rw [← CategoryTheory.Category.assoc, ← CategoryTheory.Functor.map_comp]; rw [show ((ClosedSubstack.top G.deformation.total.X).objects.ι.app b).toFunctor.map (((ClosedSubstack.top G.deformation.total.X).objects.ι.app b).toFunctor.asEquivalence.unitIso.hom.app k.fst) ≫ ((ClosedSubstack.top G.deformation.total.X).objects.ι.app b).toFunctor.asEquivalence.counitIso.hom.app (((ClosedSubstack.top G.deformation.total.X).objects.ι.app b).toFunctor.obj k.fst) = 𝟙 _ from CategoryTheory.Equivalence.functor_unit_comp ((ClosedSubstack.top G.deformation.total.X).objects.ι.app b).toFunctor.asEquivalence k.fst]; simp)
    · apply CategoryTheory.Limits.CategoricalPullback.hom_ext
      · simp only [Φ, Φinv, TauCeti.Stack.twoFiberProduct.lift_app_toFunctor,
          TauCeti.Stack.twoFiberProduct.liftApp_map_fst, CategoryTheory.Functor.comp_map,
          CategoryTheory.Functor.id_map]
        exact (((ClosedSubstack.top G.deformation.total.X).objects.ι.app b).toFunctor.asEquivalence.unitIso.hom.naturality φ.fst)
      · show φ.snd ≫ 𝟙 _ = 𝟙 _ ≫ φ.snd; simp
    · exact CategoryTheory.Limits.CategoricalPullback.mkIso
        (((ClosedSubstack.top G.deformation.total.X).objects.ι.app b).toFunctor.asEquivalence.counitIso.app k.fst)
        (Iso.refl _)
        (by simp only [LocallyDiscrete.mk_as, CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.id_obj, CategoryTheory.Iso.refl_hom, CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]; have h1 : ∀ X, ((Φ.app b).toFunctor.obj X).iso = TauCeti.Stack.twoFiberProduct.liftIso G.deformation.parameter t (TauCeti.Stack.twoFiberProduct.fst _ _ ≫ ((ClosedSubstack.top G.deformation.total.X).inclusionOver G.deformation.total).left) (TauCeti.Stack.twoFiberProduct.snd _ _) ((α_ _ _ _) ≪≫ TauCeti.Stack.twoFiberProduct.iso _ _) b X := fun X => rfl; have h2 : ∀ X, ((Φinv.app b).toFunctor.obj X).iso = TauCeti.Stack.twoFiberProduct.liftIso (((ClosedSubstack.top G.deformation.total.X).inclusionOver G.deformation.total).left.vcomp G.deformation.parameter) t (TauCeti.Stack.twoFiberProduct.fst _ _ ≫ e.inv) (TauCeti.Stack.twoFiberProduct.snd _ _) ((α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso _ (α_ _ _ _).symm ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso e.counit _) ≪≫ Bicategory.whiskerLeftIso _ (λ_ _) ≪≫ TauCeti.Stack.twoFiberProduct.iso _ _) b X := fun X => rfl; simp [h1, h2, TauCeti.Stack.twoFiberProduct.liftIso_hom, CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app, CategoryTheory.Pseudofunctor.StrongTrans.whiskerLeft_as_app, CategoryTheory.Pseudofunctor.StrongTrans.whiskerRight_as_app, CategoryTheory.Pseudofunctor.StrongTrans.associator_hom_as_app, CategoryTheory.Pseudofunctor.StrongTrans.leftUnitor_hom_as_app, CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_counit_hom_as_app, TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]; change (G.deformation.parameter.app b).toFunctor.map (((ClosedSubstack.top G.deformation.total.X).objects.ι.app b).toFunctor.asEquivalence.counitIso.hom.app k.fst) ≫ k.iso.hom = 𝟙 _ ≫ (G.deformation.parameter.app b).toFunctor.map ((e.counit.hom.as.app b).toNatTrans.app k.fst) ≫ 𝟙 _ ≫ k.iso.hom; simp [e, CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_counit_hom_as_app])
    · apply CategoryTheory.Limits.CategoricalPullback.hom_ext
      · simp only [Φ, Φinv, TauCeti.Stack.twoFiberProduct.lift_app_toFunctor,
          TauCeti.Stack.twoFiberProduct.liftApp_map_fst, CategoryTheory.Functor.comp_map,
          CategoryTheory.Functor.id_map]
        exact (((ClosedSubstack.top G.deformation.total.X).objects.ι.app b).toFunctor.asEquivalence.counitIso.hom.naturality φ.fst)
      · show φ.snd ≫ 𝟙 _ = 𝟙 _ ≫ φ.snd; simp
  haveI := hΦ
  have hp'E : IsRepresentableWith (HoldsViaSome @Etale)
      (p ≫ (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence Φ).hom) :=
    (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Etale)
      (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence Φ) p).mp hpE
  have hp'S : IsRepresentableWith (HoldsViaSome @Surjective)
      (p ≫ (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence Φ).hom) :=
    (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Surjective)
      (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence Φ) p).mp hpS
  have hflatf : Flat (yoneda.preimage (homOfStrongTrans
      ((p ≫ (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence Φ).hom) ≫
        TauCeti.Stack.twoFiberProduct.snd _ _))) :=
    G.parameterFlat T t U _ hp'E hp'S
  rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at hflatf
  have hiso3 : (p ≫ Φ) ≫ TauCeti.Stack.twoFiberProduct.snd _ _ ≅
      p ≫ TauCeti.Stack.twoFiberProduct.snd _ _ :=
    (α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso _
      (TauCeti.Stack.twoFiberProduct.liftCompSnd _ _ _ _ _)
  convert hflatf using 1
  exact (preimage_homOfStrongTrans_eq_of_iso hiso3).symm

set_option backward.isDefEq.respectTransparency false in
/-- Let `i : Y' → Y` be a regular closed immersion of codimension `c` into a stack of pure dimension `n`.
The Gysin map of `i` sends the fundamental class of `Y` to the fundamental class of `Y ×_Y Y'`. -/
theorem refinedGysin_id_fundamentalClass {Y' Y : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (i : StackOver.Hom Y' Y) (c : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension c i.left)
    (n : ℤ) (hn : 0 ≤ n) (hdim : ∀ x : GeometricPoint Y.X, HasDimensionAt Y x n) :
    refinedGysin hY' hY hY i (𝟙 Y.toOver) c hi n
        (closedSubstackFundamentalChowClass Y hY (ClosedSubstack.top _) n) =
      closedSubstackFundamentalChowClass (StackOver.twoFibreProduct (𝟙 Y.toOver) i)
        (twoFibreProduct_dmFiniteType hY' hY hY i (𝟙 Y.toOver)) (ClosedSubstack.top _) (n - (c : ℤ)) := by
  obtain ⟨G, hG⟩ := refinedGysin_eq_gysin hY' hY hY i (𝟙 Y.toOver) c hi
  have hι : ∀ (Z : StackInGroupoids.{0}) [(ClosedSubstack.top Z).objects.IsClosedUnderMapObj]
      (b : LocallyDiscrete Scheme.{0}ᵒᵖ),
      (((ClosedSubstack.top Z).objects.ι).app b).toFunctor.IsEquivalence := by
    intro Z _ b
    show (((ClosedSubstack.top Z).objects.prop b).ι).IsEquivalence
    have hprop : (ClosedSubstack.top Z).objects.prop b = ⊤ :=
      congrFun (ClosedSubstack.top_objects_prop Z) b
    exact CategoryTheory.ObjectProperty.isEquivalence_ι hprop
  haveI : (ClosedSubstack.top Y.X).objects.IsClosedUnderMapObj :=
    (ClosedSubstack.top Y.X).isClosedUnderMapObj
  haveI : ∀ b, (((ClosedSubstack.top Y.X).objects.ι).app b).toFunctor.IsEquivalence :=
    hι Y.X
  have hpure : ∀ x : GeometricPoint ((ClosedSubstack.top Y.X).toStackOver Y).X,
      HasDimensionAt ((ClosedSubstack.top Y.X).toStackOver Y) x n := by
    refine closedSubstack_hasDimensionAt_of_cone_equivalence
      ((𝟙 Y.toOver : StackOver.Hom Y Y).left)
      ((𝟙 Y.toOver : StackOver.Hom Y Y).left) (ClosedSubstack.top Y.X)
      (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
        (ClosedSubstack.top Y.X).objects.ι).symm ?_ ?_
    · refine ⟨?_⟩
      show ((Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
          (ClosedSubstack.top Y.X).objects.ι).inv ≫
          (ClosedSubstack.top Y.X).objects.ι) ≫ ((𝟙 Y.toOver : StackOver.Hom Y Y).left) ≅
          ((𝟙 Y.toOver : StackOver.Hom Y Y).left)
      exact (Bicategory.whiskerRightIso
        (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
          (ClosedSubstack.top Y.X).objects.ι).counit _) ≪≫ (λ_ _)
    · intro x
      rw [hasDimensionAt_def]
      have hx := hdim x
      rw [hasDimensionAt_def] at hx
      obtain ⟨A, hA, u, φ, R, ξ, hξ, a, b, h1, h2, h3⟩ := hx
      refine ⟨A, ?_, u, φ, R, ξ, hξ, a, b, h1, h2, h3⟩
      exact hA
  have hflatF := isFlatMorphismDMStacks_top_inclusionOver_vcomp_parameter hY' hY i c G
  have hopen : (ClosedSubstack.top G.deformation.total.X).inverseImage
        (G.deformation.zero.openComplement G.deformation.total).2.left =
      (ClosedSubstack.top Y.X).inverseImage G.deformation.openProjection.left := by
    rw [closedSubstack_top_inverseImage_eq, closedSubstack_top_inverseImage_eq]
  have hgg : refinedGysin hY' hY hY i (𝟙 Y.toOver) c hi n = G.gysin hY n := hG n
  rw [hgg]
  refine (G.gysin_eq_fundamental_iff_of_flat hY n hn (ClosedSubstack.top Y.X)
    (ClosedSubstack.top (StackOver.twoFibreProduct (𝟙 Y.toOver) i).X)
    (ClosedSubstack.top G.deformation.total.X) hopen ?_ hflatF).mpr ?_
  · intro A hA hmax
    exact regularSpecialization_flatDimension G hY (ClosedSubstack.top Y.X) n hn hpure
      (ClosedSubstack.top G.deformation.total.X) hopen hflatF A hA hmax
  · show chowProperPushforward K n G.coneFinite G.normalFinite G.embed G.embedProper
        (closedSubstackFundamentalChowClass
          (G.deformation.zero.toStackOver G.deformation.total) G.coneFinite
          ((ClosedSubstack.top G.deformation.total.X).inverseImage
            (G.deformation.zero.inclusionOver G.deformation.total).left) n)
      = closedSubstackFundamentalChowClass
          (bundleTotalSpace (twoFibreProduct_dmFiniteType hY' hY hY i (𝟙 Y.toOver)).1 G.bundle)
          G.normalFinite
          ((ClosedSubstack.top _).inverseImage
            (bundleProj (twoFibreProduct_dmFiniteType hY' hY hY i (𝟙 Y.toOver)).1 G.bundle).left) n
    rw [closedSubstack_top_inverseImage_eq, closedSubstack_top_inverseImage_eq]
    obtain ⟨heq, -⟩ := refinedGysinGeometry_embed_isFiberwiseEquiv_of_id hY' hY i
      (twoFibreProduct_dmFiniteType hY' hY hY i (𝟙 Y.toOver)) G
    obtain ⟨hproper, hflat_e, hpure_e⟩ := equiv_isProper_flat_pureDimensionZero
      G.coneFinite G.normalFinite G.embed heq
    have hbij := rationalChowFlatPullback_bijective_of_isFiberwiseEquiv G.coneFinite
      G.normalFinite G.embed heq hflat_e hpure_e n
    apply hbij.1
    have hpush_eq : chowProperPushforward K n G.coneFinite G.normalFinite G.embed G.embedProper
          (closedSubstackFundamentalChowClass
            (G.deformation.zero.toStackOver G.deformation.total) G.coneFinite
            (ClosedSubstack.top _) n)
        = chowProperPushforward K n G.coneFinite G.normalFinite G.embed hproper
          (closedSubstackFundamentalChowClass
            (G.deformation.zero.toStackOver G.deformation.total) G.coneFinite
            (ClosedSubstack.top _) n) := rfl
    rw [hpush_eq]
    have hcomp := rationalChowFlatPullback_comp_pushforward_of_isEquivalence
      G.coneFinite G.normalFinite G.embed
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp heq) hproper hflat_e hpure_e n
      (closedSubstackFundamentalChowClass
        (G.deformation.zero.toStackOver G.deformation.total) G.coneFinite
        (ClosedSubstack.top _) n)
    have hrhs : rationalChowFlatPullback G.coneFinite G.normalFinite G.embed hflat_e 0 hpure_e n
          (closedSubstackFundamentalChowClass _ G.normalFinite (ClosedSubstack.top _) n)
        = closedSubstackFundamentalChowClass _ G.coneFinite (ClosedSubstack.top _)
          (n + (((0 : ℕ) : ℤ))) := by
      rw [rationalChowFlatPullback_closedSubstackFundamentalChowClass G.coneFinite
        G.normalFinite G.embed hflat_e hpure_e (ClosedSubstack.top _), closedSubstack_top_inverseImage_eq]
    apply rationalChowReindex_injective (Int.add_zero n)
    rw [hcomp, hrhs]
    exact (closedSubstackFundamentalChowClass_reindex G.coneFinite _
      (Int.add_zero n)).symm

/-- Let `i : Y' → Y` be a regular closed immersion of codimension `c` into a stack of pure dimension `n`,
let `g : Z → Y` be a morphism and `V` a closed substack of `Z` which is flat over `Y` of pure relative
dimension `r`. The Gysin map of `i` along `g` sends the class of `V` to the class of the inverse image of
`V` in `Z ×_Y Y'`. -/
theorem refinedGysin_closedSubstack_of_flat {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z)
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y) (c : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension c i.left)
    (n : ℤ) (hn : 0 ≤ n) (hdim : ∀ x : GeometricPoint Y.X, HasDimensionAt Y x n)
    (V : ClosedSubstack Z.X) (r : ℕ)
    (hflat : IsFlatMorphismDMStacks ((V.inclusionOver Z).left.vcomp g.left))
    (hpure : IsPureRelativeDimensionDMStacks ((V.inclusionOver Z).left.vcomp g.left) r) :
    refinedGysin hY' hY hZ i g c hi (n + (r : ℤ))
        (closedSubstackFundamentalChowClass Z hZ V (n + (r : ℤ))) =
      closedSubstackFundamentalChowClass (StackOver.twoFibreProduct g i)
        (twoFibreProduct_dmFiniteType hY' hY hZ i g)
        (V.inverseImage (StackOver.twoFibreProductFst g i).left) (n + (r : ℤ) - (c : ℤ)) := by
  classical
  let f : StackOver.Hom (V.toStackOver Z) Y :=
    (show (V.toStackOver Z).toOver ⟶ Y.toOver from (V.inclusionOver Z) ≫ g)
  have hf_flat : IsFlatMorphismDMStacks f.left := hflat
  have hf_pure : IsPureRelativeDimensionDMStacks f.left r := hpure
  have hVs : IsSeparatedDMFiniteType (V.toStackOver Z) :=
    isSeparatedDMFiniteType_closedSubstack Z hZ V
  have hj : IsProperMorphismDMStacks hVs hZ (V.inclusionOver Z) :=
    closedSubstack_inclusionOver_isProper hZ V hVs
  have hftop : rationalChowFlatPullback hVs hY f hf_flat r hf_pure n
        (closedSubstackFundamentalChowClass Y hY (ClosedSubstack.top _) n) =
      closedSubstackFundamentalChowClass (V.toStackOver Z) hVs (ClosedSubstack.top _)
        (n + (r : ℤ)) := by
    rw [rationalChowFlatPullback_closedSubstackFundamentalChowClass hVs hY f hf_flat hf_pure
      (ClosedSubstack.top _)]
    exact congrArg (closedSubstackFundamentalChowClass _ hVs · (n + (r : ℤ)))
      (closedSubstack_top_inverseImage_eq f.left)
  obtain ⟨q, hq, hcart, hproper_eq⟩ := refinedGysin_proper hY' hY hZ hVs i g c hi
    (V.inclusionOver Z) hj (n + (r : ℤ))
  obtain ⟨q₁, hq₁flat, hq₁pure, -, hflat_eq⟩ := refinedGysin_flat hY' hY hY hVs i
    (𝟙 Y.toOver) c hi f hf_flat r hf_pure n
  have hstep3 : refinedGysin hY' hY hVs i f c hi (n + (r : ℤ))
        (closedSubstackFundamentalChowClass (V.toStackOver Z) hVs (ClosedSubstack.top _)
          (n + (r : ℤ))) =
      rationalChowReindex (show (n - (c : ℤ)) + (r : ℤ) = n + (r : ℤ) - (c : ℤ) by
          push_cast; omega)
        (closedSubstackFundamentalChowClass (StackOver.twoFibreProduct f i)
          (twoFibreProduct_dmFiniteType hY' hY hVs i f) (ClosedSubstack.top _)
          ((n - (c : ℤ)) + (r : ℤ))) := by
    have h3 := LinearMap.congr_fun hflat_eq
      (closedSubstackFundamentalChowClass Y hY (ClosedSubstack.top _) n)
    simp only [LinearMap.comp_apply] at h3
    rw [hftop, refinedGysin_id_fundamentalClass hY' hY i c hi n hn hdim,
      rationalChowFlatPullback_closedSubstackFundamentalChowClass _ _ q₁ hq₁flat hq₁pure
        (ClosedSubstack.top _)] at h3
    have h3t := h3.trans (congrArg (rationalChowReindex
        (show (n - (c : ℤ)) + (r : ℤ) = n + (r : ℤ) - (c : ℤ) by push_cast; omega))
      (congrArg (closedSubstackFundamentalChowClass _ _ · ((n - (c : ℤ)) + (r : ℤ)))
        (closedSubstack_top_inverseImage_eq q₁.left)))
    dsimp only at h3t
    rw [Category.comp_id] at h3t
    exact h3t
  have hproper_apply := LinearMap.congr_fun hproper_eq
    (closedSubstackFundamentalChowClass (V.toStackOver Z) hVs (ClosedSubstack.top _)
      (n + (r : ℤ)))
  simp only [LinearMap.comp_apply] at hproper_apply
  have hstep1 : chowProperPushforward K (n + (r : ℤ)) hVs hZ (V.inclusionOver Z) hj
        (closedSubstackFundamentalChowClass (V.toStackOver Z) hVs (ClosedSubstack.top _)
          (n + (r : ℤ))) =
      closedSubstackFundamentalChowClass Z hZ V (n + (r : ℤ)) :=
    HodgeAtoms.bigJFixed_closed_push hZ V hVs hj _
  rw [hstep1] at hproper_apply
  calc refinedGysin hY' hY hZ i g c hi (n + (r : ℤ))
          (closedSubstackFundamentalChowClass Z hZ V (n + (r : ℤ)))
      = chowProperPushforward K (n + (r : ℤ) - (c : ℤ)) _ _ q hq
          (refinedGysin hY' hY hVs i f c hi (n + (r : ℤ))
            (closedSubstackFundamentalChowClass (V.toStackOver Z) hVs
              (ClosedSubstack.top _) (n + (r : ℤ)))) := hproper_apply
    _ = chowProperPushforward K (n + (r : ℤ) - (c : ℤ)) _ _ q hq
          (rationalChowReindex
            (show (n - (c : ℤ)) + (r : ℤ) = n + (r : ℤ) - (c : ℤ) by push_cast; omega)
            (closedSubstackFundamentalChowClass (StackOver.twoFibreProduct f i)
              (twoFibreProduct_dmFiniteType hY' hY hVs i f) (ClosedSubstack.top _)
              ((n - (c : ℤ)) + (r : ℤ)))) := congrArg _ hstep3
    _ = rationalChowReindex
          (show (n - (c : ℤ)) + (r : ℤ) = n + (r : ℤ) - (c : ℤ) by push_cast; omega)
          (chowProperPushforward K ((n - (c : ℤ)) + (r : ℤ)) _ _ q hq
            (closedSubstackFundamentalChowClass (StackOver.twoFibreProduct f i)
              (twoFibreProduct_dmFiniteType hY' hY hVs i f) (ClosedSubstack.top _)
              ((n - (c : ℤ)) + (r : ℤ)))) :=
        chowProperPushforward_reindex _ _ q hq _ _
    _ = rationalChowReindex
          (show (n - (c : ℤ)) + (r : ℤ) = n + (r : ℤ) - (c : ℤ) by push_cast; omega)
          (closedSubstackFundamentalChowClass (StackOver.twoFibreProduct g i)
            (twoFibreProduct_dmFiniteType hY' hY hZ i g)
            (V.inverseImage (StackOver.twoFibreProductFst g i).left)
            ((n - (c : ℤ)) + (r : ℤ))) :=
        congrArg _ (chowProperPushforward_top_eq_inverseImage_fundamentalClass
          hY' hY hZ i g V _ q hq hcart _)
    _ = closedSubstackFundamentalChowClass (StackOver.twoFibreProduct g i)
          (twoFibreProduct_dmFiniteType hY' hY hZ i g)
          (V.inverseImage (StackOver.twoFibreProductFst g i).left)
          (n + (r : ℤ) - (c : ℤ)) :=
        closedSubstackFundamentalChowClass_reindex _ _ _

end HodgeAtoms.Stack

