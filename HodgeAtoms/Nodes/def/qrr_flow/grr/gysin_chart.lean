module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_map
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.cone_comparison_cell
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.deformation_rigidity
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.projection_separated
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_projection_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_projection_automorphism
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.total_finite
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_morphism_identifies.exists_iso_lift_of_fibrewiseFF
import Mathlib.AlgebraicGeometry.Morphisms.Etale

public import HodgeAtoms.Nodes.«def».chow.refined_gysin
import HodgeAtoms.Nodes.«def».chow.refined_gysin.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.deformation_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_fibre
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.specialization_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.virtual_pullback_flat_base_change
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap

import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.open_complement
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.open_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.specialization_push
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.virtual_pullback_push
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {K : Type u} [Field K]
    {Y' Y Z Y₁' Y₁ Z₁ : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hY₁' : IsSeparatedDMFiniteType Y₁') (hY₁ : IsSeparatedDMFiniteType Y₁)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    (i : StackOver.Hom Y' Y) (i₁ : StackOver.Hom Y₁' Y₁)
    (g : StackOver.Hom Z Y) (g₁ : StackOver.Hom Z₁ Y₁) (d : ℕ)
    (p : StackOver.Hom Z₁ Z) (q : StackOver.Hom (StackOver.twoFibreProduct g₁ i₁)
      (StackOver.twoFibreProduct g i))
    (v : StackOver.Hom Y₁ Y) (v' : StackOver.Hom Y₁' Y')
    (hv : IsFlatMorphismDMStacks v.left)
    (hbase : IsTwoCartesian v'.left i₁.left i.left v.left)
    (hg : Nonempty (@Iso (Z₁.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g₁.left.vcomp v.left) (p.left.vcomp g.left)))
    (hsq : IsTwoCartesian q.left (StackOver.twoFibreProductFst g₁ i₁).left
      (StackOver.twoFibreProductFst g i).left p.left)
    (hsnd : Nonempty (@Iso ((StackOver.twoFibreProduct g₁ i₁).X.toSchPseudofunctor ⟶
      Y'.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      ((StackOver.twoFibreProductSnd g₁ i₁).left.vcomp v'.left)
      (q.left.vcomp (StackOver.twoFibreProductSnd g i).left)))

include hY' hY hY₁ hZ₁ hv hbase hg hsq hsnd in
/-- The normal bundles and cone embeddings compare under simultaneous flat change
of the immersion and the test stack. -/
theorem exists_bundle_comparison_flat_chart
    {hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i)}
    {hW₁ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g₁ i₁)}
    (F : RefinedGysinGeometry i g d hW) (F₁ : RefinedGysinGeometry i₁ g₁ d hW₁)
    (m : StackOver.Hom F₁.deformation.total F.deformation.total)
    (hmpar : m.left.vcomp F.deformation.parameter = F₁.deformation.parameter)
    (hm : IsTwoCartesian m.left F₁.deformation.projection.left F.deformation.projection.left p.left)
    (c : StackOver.Hom (F₁.deformation.zero.toStackOver F₁.deformation.total)
      (F.deformation.zero.toStackOver F.deformation.total))
    (hc : IsTwoCartesian c.left (F₁.deformation.zero.inclusionOver F₁.deformation.total).left
      (F.deformation.zero.inclusionOver F.deformation.total).left m.left) :
    ∃ f : StackOver.Hom (bundleTotalSpace hW₁.1 F₁.bundle) (bundleTotalSpace hW.1 F.bundle),
      IsTwoCartesian f.left (bundleProj hW₁.1 F₁.bundle).left (bundleProj hW.1 F.bundle).left
        q.left ∧
      IsTwoCartesian c.left F₁.embed.left F.embed.left f.left := by
  obtain ⟨φ, hφ, _, _, _, hcart⟩ :=
    stackDeformation_baseChange v v' hbase F.baseDeformation F₁.baseDeformation hY hY₁
      (isSeparatedDMFiniteType_deformationTotal i hY F.baseDeformation)
      (isSeparatedDMFiniteType_deformationTotal i₁ hY₁ F₁.baseDeformation)
  have hφsq := hcart hv
  obtain ⟨φ₀, hφ₀⟩ := exists_zero_fibre_map F.baseDeformation F₁.baseDeformation φ hφ
  have hφW := F.baseDeformation.isTwoCartesian_zeroProjection F₁.baseDeformation hbase hφsq hφ₀
  have hN₁ : IsTwoCartesian (F₁.toOriginalCone.left.vcomp φ₀.left) (bundleProj hW₁.1 F₁.bundle).left
      F.baseDeformation.zeroProjection.left ((StackOver.twoFibreProductSnd g₁ i₁).left.vcomp v'.left) :=
    isTwoCartesian_paste_left hφW F₁.normalIsPullback rfl rfl
  -- the two maps of deformation spaces
  let l : StackOver.Hom F₁.deformation.total F.baseDeformation.total :=
    (show F₁.deformation.total.toOver ⟶ F.baseDeformation.total.toOver from m ≫ F.deformationMap)
  let l' : StackOver.Hom F₁.deformation.total F.baseDeformation.total :=
    (show F₁.deformation.total.toOver ⟶ F.baseDeformation.total.toOver from F₁.deformationMap ≫ φ)
  have hl : l.left.vcomp F.baseDeformation.parameter = F₁.deformation.parameter :=
    (vcomp_assoc_schemeStack m.left F.deformationMap.left F.baseDeformation.parameter).symm.trans
      ((congrArg (fun k => m.left.vcomp k) F.deformationParameter).trans hmpar)
  have hl' : l'.left.vcomp F.baseDeformation.parameter = F₁.deformation.parameter :=
    (vcomp_assoc_schemeStack F₁.deformationMap.left φ.left F.baseDeformation.parameter).symm.trans
      ((congrArg (fun k => F₁.deformationMap.left.vcomp k) hφ).trans F₁.deformationParameter)
  let P := F₁.deformation.projection.left
  have h₃ : Nonempty (@Iso (F₁.deformation.total.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (F₁.deformationMap.left.vcomp (F₁.baseDeformation.projection.left.vcomp v.left))
      (P.vcomp (g₁.left.vcomp v.left))) :=
    ⟨(Pseudofunctor.StrongTrans.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) F₁.deformationProjection.some v.left ≪≫
      Pseudofunctor.StrongTrans.associator _ _ _⟩
  have hproj := nonempty_iso_projection (B := SchPseudofunctor.{u}) F.deformationProjection
    hm.twoCell h₃ hφsq.twoCell hg
  obtain ⟨T, t, ht, hs⟩ := F₁.deformationFinite.1.exists_etale_atlas
  have hdef := F.baseDeformation.nonempty_iso_of_projection hY
    (isSeparatedDMFiniteType_deformationTotal i hY F.baseDeformation).1.isAlgebraicStack
    (F.baseDeformation.isRepresentableWith_isSeparatedHom_projection hY)
    { U := T
      map := t
      isSmooth := ⟨ht.1, ht.2.1, fun T' s => by
        obtain ⟨R, π, hπ⟩ := ht.2.2 T' s
        exact ⟨R, π, @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ⟩⟩
      isSurjective := hs } ht l l' (hl.symm ▸ F₁.parameterFlat) (hl.trans hl'.symm) hproj
  -- the two maps from the cone to the cone of the base
  obtain ⟨z⟩ := nonempty_iso_cone (B := SchPseudofunctor.{u}) hc.twoCell F.embedIsSpecialFibre
    F₁.embedIsSpecialFibre hφ₀.twoCell hdef
  obtain ⟨ζ, -⟩ := IntrinsicConeDescent.exists_iso_lift_of_fibrewiseFF _
    (fun S => (isClosedImmersion_fibrewise_fullyFaithful
      (F.baseDeformation.zero.inclusionOver F.baseDeformation.total).left
      F.baseDeformation.zero.isClosedImmersion S.as.unop).symm) z
  have hC := F.deformation.isTwoCartesian_zeroProjection F₁.deformation hsq hm hc
  obtain ⟨σ⟩ := hsnd
  obtain ⟨ε⟩ := F.embedOverCentre
  obtain ⟨ε₁⟩ := F₁.embedOverCentre
  obtain ⟨f, hf, hfe⟩ := exists_bundle_map F.normalIsPullback hN₁ σ hC ε ε₁ ζ
    (F₁.deformation.exists_automorphism_zeroProjection hZ₁.1 hZ₁.2.2 hY'.1 hY'.2.1 rfl
      (f₀ := (show (StackOver.twoFibreProduct g₁ i₁).toOver ⟶ Y'.toOver from
        StackOver.twoFibreProductSnd g₁ i₁ ≫ v')) rfl)
  obtain ⟨f', rfl⟩ := exists_over_hom (bundleProj hW.1 F.bundle) (bundleProj hW₁.1 F₁.bundle) q f
    hf.twoCell
  exact ⟨f', hf, hfe⟩

include hv hbase hg hsq hsnd in
/-- Proper pushforward on a flat test square commutes with refined Gysin
after a flat change of the ambient stack, without fixing a dimension for the chart. -/
@[blueprint "HodgeAtoms.Stack.refinedGysin_proper_flat_chart"]
theorem refinedGysin_proper_flat_chart
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hi₁ : IsStackRegularClosedImmersionOfCodimension d i₁.left)
    (hp : IsProperMorphismDMStacks hZ₁ hZ p) (hf : IsFlatMorphismDMStacks p.left)
    (hq : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hY₁' hY₁ hZ₁ i₁ g₁)
      (twoFibreProduct_dmFiniteType hY' hY hZ i g) q) (a : ℤ) :
    (refinedGysin hY' hY hZ i g d hi a).comp (chowProperPushforward K a hZ₁ hZ p hp) =
      (chowProperPushforward K (a - (d : ℤ)) _ _ q hq).comp
        (refinedGysin hY₁' hY₁ hZ₁ i₁ g₁ d hi₁ a) := by
  obtain ⟨F, hF⟩ := refinedGysin_eq_gysin hY' hY hZ i g d hi
  obtain ⟨F₁, hF₁⟩ := refinedGysin_eq_gysin hY₁' hY₁ hZ₁ i₁ g₁ d hi₁
  obtain ⟨m, hpar, hmP, -, hmprop, hcart⟩ := stackDeformation_baseChange p q hsq F.deformation
    F₁.deformation hZ hZ₁ F.deformationFinite F₁.deformationFinite
  have hm := hmprop hp
  obtain ⟨c, hcsq⟩ := exists_zero_fibre_map F.deformation F₁.deformation m hpar
  obtain ⟨o, ho⟩ := exists_openComplement_map_deformation F.deformation F₁.deformation m hpar
  have hoP := isTwoCartesian_openProjection F.deformation F₁.deformation F.openProduct
    F₁.openProduct hpar hmP ho.twoCell
  have hc : IsProperMorphismDMStacks F₁.coneFinite F.coneFinite c :=
    isProperMorphismDMStacks_of_closedSubstacks F₁.deformationFinite F.deformationFinite m hm
      F₁.deformation.zero F.deformation.zero F₁.coneFinite F.coneFinite c hcsq.twoCell
  obtain ⟨u, hu, hue⟩ := exists_bundle_comparison_flat_chart hY' hY hY₁ hZ₁ i i₁ g g₁ d
    p q v v' hv hbase hg hsq hsnd F F₁ m hpar (hcart hf) c hcsq
  rw [hF, hF₁]
  exact normalConeBundleVirtualPullback_properPushforward d F.toNormalConeEmbeddingInBundle
    F₁.toNormalConeEmbeddingInBundle p hp q hq c hc
    (fun k x => stackDeformationSpecialization_properPushforward F.deformation F₁.deformation hZ hZ₁
      F.deformationFinite F₁.deformationFinite F.parameterFlat F₁.parameterFlat F.openFlat F.openDim
      F₁.openFlat F₁.openDim F.coneFinite F₁.coneFinite p hp m hm hpar c hc hcsq o ho hoP k x)
    u hu hue.twoCell a

end HodgeAtoms.Stack
