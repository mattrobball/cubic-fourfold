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
    (hv : IsFlatMorphismDMStacks v.left) (l : ℕ)
    (hl : IsPureRelativeDimensionDMStacks v.left l)
    (hbase : IsTwoCartesian v'.left i₁.left i.left v.left)
    (hg : Nonempty (@Iso (Z₁.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g₁.left.vcomp v.left) (p.left.vcomp g.left)))
    (hsq : IsTwoCartesian q.left (StackOver.twoFibreProductFst g₁ i₁).left
      (StackOver.twoFibreProductFst g i).left p.left)
    (hsnd : Nonempty (@Iso ((StackOver.twoFibreProduct g₁ i₁).X.toSchPseudofunctor ⟶
      Y'.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      ((StackOver.twoFibreProductSnd g₁ i₁).left.vcomp v'.left)
      (q.left.vcomp (StackOver.twoFibreProductSnd g i).left)))

include hY' hY hY₁ hZ₁ hv hl hbase hg hsq hsnd in
/-- The normal bundles and cone embeddings compare under simultaneous flat change
of the immersion and the test stack. -/
theorem exists_bundle_comparison_flat_ambient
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
  obtain ⟨φ, hφ, hφsq, _, _⟩ :=
    exists_deformation_baseChange_flat v v' hbase F.baseDeformation F₁.baseDeformation hY hY₁
      (isSeparatedDMFiniteType_deformationTotal i hY F.baseDeformation)
      (isSeparatedDMFiniteType_deformationTotal i₁ hY₁ F₁.baseDeformation) hv hl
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

include hv hl hbase hg hsq hsnd in
/-- Refined Gysin commutes with simultaneous flat base change of the regular
immersion and its test, along compatible maps of the centres. -/
theorem refinedGysin_flat_ambient
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hi₁ : IsStackRegularClosedImmersionOfCodimension d i₁.left)
    (hp : IsFlatMorphismDMStacks p.left) (n : ℕ) (hn : IsPureRelativeDimensionDMStacks p.left n)
    (hq : IsFlatMorphismDMStacks q.left) (hqn : IsPureRelativeDimensionDMStacks q.left n)
    (a : ℤ) :
    (refinedGysin hY₁' hY₁ hZ₁ i₁ g₁ d hi₁ (a + (n : ℤ))).comp
        (rationalChowFlatPullback hZ₁ hZ p hp n hn a) =
      rationalChowReindex (X := (StackOver.twoFibreProduct g₁ i₁).X)
          (show a - (d : ℤ) + n = a + n - d by omega) ∘ₗ
        rationalChowFlatPullback (twoFibreProduct_dmFiniteType hY₁' hY₁ hZ₁ i₁ g₁)
          (twoFibreProduct_dmFiniteType hY' hY hZ i g) q hq n hqn (a - (d : ℤ)) ∘ₗ
        refinedGysin hY' hY hZ i g d hi a := by
  obtain ⟨F, hF⟩ := refinedGysin_eq_gysin hY' hY hZ i g d hi
  obtain ⟨F₁, hF₁⟩ := refinedGysin_eq_gysin hY₁' hY₁ hZ₁ i₁ g₁ d hi₁
  obtain ⟨m, hmpar, hmsq, hm, hmn⟩ :=
    exists_deformation_baseChange_flat p q hsq F.deformation F₁.deformation hZ hZ₁
      F.deformationFinite F₁.deformationFinite hp hn
  obtain ⟨c, hc⟩ := exists_zero_fibre_map F.deformation F₁.deformation m hmpar
  obtain ⟨hcflat, hcn⟩ :=
    isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hc) hm hmn
  have hspec := stackDeformationSpecialization_flatPullback_of_isTwoCartesian p F.deformation
    F₁.deformation hZ hZ₁ F.deformationFinite F₁.deformationFinite F.parameterFlat
    F₁.parameterFlat F.openFlat F.openDim F₁.openFlat F₁.openDim hp n hn F.coneFinite
    F₁.coneFinite m hmpar hmsq hm hmn c hc hcflat hcn
  obtain ⟨u, hu1, hue⟩ := exists_bundle_comparison_flat_ambient hY' hY hY₁ hZ₁ i i₁ g g₁ d
    p q v v' hv l hl hbase hg hsq hsnd F F₁ m hmpar hmsq c hc
  have hmain := normalConeBundleVirtualPullback_flatPullback_of_isTwoCartesian
    (K := K)
    (W := StackOver.twoFibreProduct g i)
    (Z := Z)
    (W₁ := StackOver.twoFibreProduct g₁ i₁)
    (Z₁ := Z₁)
    (w := StackOver.twoFibreProductFst g i)
    (w₁ := StackOver.twoFibreProductFst g₁ i₁)
    (hW := twoFibreProduct_dmFiniteType hY' hY hZ i g)
    (hW₁ := twoFibreProduct_dmFiniteType hY₁' hY₁ hZ₁ i₁ g₁)
    (hZ := hZ) (hZ₁ := hZ₁)
    (r := d) (E := F.normalModule) (E₁ := F₁.normalModule)
    (G := F.toNormalConeEmbeddingInBundle)
    (G₁ := F₁.toNormalConeEmbeddingInBundle)
    (p := p) (hp := hp) (n := n) (hn := hn)
    (q := q) (hq := hq) (hqn := hqn) (_hsq := hsq)
    (c := c) (hcflat := hcflat) (hcn := hcn)
    (hspec := hspec) (u := u) (hu := hu1) (hue := hue)
  rw [hF₁, hF]
  exact hmain a

end HodgeAtoms.Stack
