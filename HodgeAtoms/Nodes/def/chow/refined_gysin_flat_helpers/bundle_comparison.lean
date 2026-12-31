module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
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

/-!
# The map of normal bundles for a flat base change

For a flat map `p : Z₁ ⟶ Z` and refined Gysin geometries over `Z` and `Z₁`, for maps to `Y` and from
`Y'` to `Y` that agree up to 2-isomorphism, there is a map of the
normal bundles over the base change of the centres, which is Cartesian and carries the normal cone
over `Z₁` to the normal cone over `Z`.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- A map of stacks between two stacks over `W₁` and `W` that commutes with a map `W₁ ⟶ W` over the
base is a map over the base. -/
theorem exists_over_hom {B : Scheme.{u}} {N N₁ W W₁ : StackOver B} (a : StackOver.Hom N W)
    (b : StackOver.Hom N₁ W₁) (q : StackOver.Hom W₁ W) (f : StackInGroupoids.Hom N₁.X N.X)
    (e : Nonempty (@Iso (N₁.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (f.vcomp a.left) (b.left.vcomp q.left))) :
    ∃ g : StackOver.Hom N₁ N, g.left = f := by
  obtain ⟨e⟩ := e
  have h : (f.vcomp a.left).vcomp W.toBase = (b.left.vcomp q.left).vcomp W.toBase :=
    hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e W.toBase)
  have h' : f.vcomp N.toBase = N₁.toBase :=
    (congrArg (fun k => f.vcomp k) (Over.w a).symm).trans
      ((vcomp_assoc_schemeStack f a.left W.toBase).trans (h.trans
        ((vcomp_assoc_schemeStack b.left q.left W.toBase).symm.trans
          ((congrArg (fun k => b.left.vcomp k) (Over.w q)).trans (Over.w b)))))
  exact ⟨Over.homMk f h', rfl⟩

/-- The map of the centres commutes with the projections to `Y'`. -/
private theorem nonempty_iso_snd {B : Scheme.{u}} {Y' Y Z Z₁ : StackOver B}
    {i i₁ : StackOver.Hom Y' Y} (hi : IsClosedImmersion i.left)
    (hi₁ : Nonempty (@Iso (Y'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory i₁.left i.left)) {g : StackOver.Hom Z Y}
    {p : StackOver.Hom Z₁ Z} {g₁ : StackOver.Hom Z₁ Y}
    (hg₁ : Nonempty (@Iso (Z₁.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory g₁.left (p.left.vcomp g.left)))
    {q : StackOver.Hom (StackOver.twoFibreProduct g₁ i₁) (StackOver.twoFibreProduct g i)}
    (hsq : IsTwoCartesian q.left (StackOver.twoFibreProductFst g₁ i₁).left
      (StackOver.twoFibreProductFst g i).left p.left) :
    Nonempty (@Iso ((StackOver.twoFibreProduct g₁ i₁).X.toSchPseudofunctor ⟶
        Y'.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (StackOver.twoFibreProductSnd g₁ i₁).left
      (q.left.vcomp (StackOver.twoFibreProductSnd g i).left)) := by
  let gL : Z.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := g.left
  let pL : Z₁.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := p.left
  let iL : Y'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := i.left
  let g₁L : Z₁.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := g₁.left
  let i₁L : Y'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := i₁.left
  obtain ⟨γ⟩ : Nonempty (g₁L ≅ pL ≫ gL) := hg₁
  obtain ⟨ι⟩ : Nonempty (i₁L ≅ iL) := hi₁
  let P := StackOver.twoFibreProduct g i
  let P₁ := StackOver.twoFibreProduct g₁ i₁
  let qL : P₁.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor := q.left
  let a : P.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := (StackOver.twoFibreProductFst g i).left
  let b : P.X.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor := (StackOver.twoFibreProductSnd g i).left
  let a₁ : P₁.X.toSchPseudofunctor ⟶ Z₁.X.toSchPseudofunctor :=
    (StackOver.twoFibreProductFst g₁ i₁).left
  let b₁ : P₁.X.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
    (StackOver.twoFibreProductSnd g₁ i₁).left
  obtain ⟨c⟩ : Nonempty (a ≫ gL ≅ b ≫ iL) :=
    (stackTwoFibreProductCartesianCell_isTwoCartesian g.left i.left).twoCell
  obtain ⟨c₁⟩ : Nonempty (a₁ ≫ g₁L ≅ b₁ ≫ i₁L) :=
    (stackTwoFibreProductCartesianCell_isTwoCartesian g₁.left i₁.left).twoCell
  obtain ⟨d⟩ : Nonempty (qL ≫ a ≅ a₁ ≫ pL) := hsq.twoCell
  obtain ⟨e, -⟩ := IntrinsicConeDescent.exists_iso_lift_of_fibrewiseFF iL
    (fun S => (isClosedImmersion_fibrewise_fullyFaithful i.left hi S.as.unop).symm)
    (Bicategory.whiskerLeftIso b₁ ι.symm ≪≫ c₁.symm ≪≫ Bicategory.whiskerLeftIso a₁ γ ≪≫
      (α_ a₁ pL gL).symm ≪≫ Bicategory.whiskerRightIso d.symm gL ≪≫ α_ qL a gL ≪≫
      Bicategory.whiskerLeftIso qL c ≪≫ (α_ qL b iL).symm : b₁ ≫ iL ≅ (qL ≫ b) ≫ iL)
  exact ⟨e⟩

/-- The normal bundle over the second centre as a base change of the zero fibre of the deformation of
the first centre, and the comparison of the two maps from the normal cone to that zero fibre. The maps
of the deformation spaces and of the zero fibres only have to commute with the maps to `Z`. -/
private theorem exists_bundle_comparison_data {K : Type u} [Field K]
    {Y' Y Z Z₁ : StackOver (Spec (CommRingCat.of K))}
    (hY : IsSeparatedDMFiniteType Y) (i i₁ : StackOver.Hom Y' Y)
    (hi₁ : Nonempty (@Iso (Y'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory i₁.left i.left)) (g : StackOver.Hom Z Y) (d : ℕ)
    (p : StackOver.Hom Z₁ Z) (g₁ : StackOver.Hom Z₁ Y)
    (hg₁ : Nonempty (@Iso (Z₁.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory g₁.left (p.left.vcomp g.left)))
    {hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i)}
    {hW₁ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g₁ i₁)}
    (F : RefinedGysinGeometry i g d hW) (F₁ : RefinedGysinGeometry i₁ g₁ d hW₁)
    (m : StackOver.Hom F₁.deformation.total F.deformation.total)
    (hmpar : m.left.vcomp F.deformation.parameter = F₁.deformation.parameter)
    (hm : Nonempty (@Iso (F₁.deformation.total.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (m.left.vcomp F.deformation.projection.left)
      (F₁.deformation.projection.left.vcomp p.left)))
    (c : StackOver.Hom (F₁.deformation.zero.toStackOver F₁.deformation.total)
      (F.deformation.zero.toStackOver F.deformation.total))
    (hc : IsTwoCartesian c.left (F₁.deformation.zero.inclusionOver F₁.deformation.total).left
      (F.deformation.zero.inclusionOver F.deformation.total).left m.left) :
    ∃ φ₀ : StackOver.Hom (F₁.baseDeformation.zero.toStackOver F₁.baseDeformation.total)
        (F.baseDeformation.zero.toStackOver F.baseDeformation.total),
      IsTwoCartesian (F₁.toOriginalCone.left.vcomp φ₀.left) (bundleProj hW₁.1 F₁.bundle).left
        F.baseDeformation.zeroProjection.left (StackOver.twoFibreProductSnd g₁ i₁).left ∧
      Nonempty (@Iso ((F₁.deformation.zero.toStackOver F₁.deformation.total).X.toSchPseudofunctor ⟶
          (F.baseDeformation.zero.toStackOver F.baseDeformation.total).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (F₁.embed.left.vcomp (F₁.toOriginalCone.left.vcomp φ₀.left))
        ((c.left.vcomp F.embed.left).vcomp F.toOriginalCone.left)) := by
  obtain ⟨φ, φ₀, hφ, hφp, hφ₀, hφW⟩ :=
    F.baseDeformation.exists_comparison F₁.baseDeformation hi₁ hY
  have hN₁ : IsTwoCartesian (F₁.toOriginalCone.left.vcomp φ₀.left) (bundleProj hW₁.1 F₁.bundle).left
      F.baseDeformation.zeroProjection.left (StackOver.twoFibreProductSnd g₁ i₁).left :=
    isTwoCartesian_paste_left hφW F₁.normalIsPullback rfl
      (Category.comp_id (obj := StackInGroupoids.{u}) (StackOver.twoFibreProductSnd g₁ i₁).left).symm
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
  have hproj := nonempty_iso_projection (B := SchPseudofunctor.{u}) F.deformationProjection
    hm F₁.deformationProjection hφp hg₁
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
  exact ⟨φ₀, hN₁, ⟨ζ⟩⟩

/-- **The map of normal bundles.** Let `p : Z₁ ⟶ Z`, and let `F` be a refined Gysin geometry of
`i` for `g` and `F₁` one of `i₁` for `g₁`, where `i₁ ≅ i` and `g₁ ≅ p ≫ g`. For maps of the deformation spaces and of their zero
fibres that are Cartesian over `p`, there is a map of the normal bundles which is Cartesian over
the map of the centres and Cartesian for the embeddings of the normal cones. -/
theorem exists_bundle_comparison {K : Type u} [Field K]
    {Y' Y Z Z₁ : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ₁ : IsSeparatedDMFiniteType Z₁) (i i₁ : StackOver.Hom Y' Y)
    (hi₁ : Nonempty (@Iso (Y'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory i₁.left i.left)) (g : StackOver.Hom Z Y) (d : ℕ)
    (p : StackOver.Hom Z₁ Z) (g₁ : StackOver.Hom Z₁ Y)
    (hg₁ : Nonempty (@Iso (Z₁.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory g₁.left (p.left.vcomp g.left)))
    {hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i)}
    {hW₁ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g₁ i₁)}
    (F : RefinedGysinGeometry i g d hW) (F₁ : RefinedGysinGeometry i₁ g₁ d hW₁)
    (q : StackOver.Hom (StackOver.twoFibreProduct g₁ i₁) (StackOver.twoFibreProduct g i))
    (hsq : IsTwoCartesian q.left (StackOver.twoFibreProductFst g₁ i₁).left
      (StackOver.twoFibreProductFst g i).left p.left)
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
  obtain ⟨φ₀, hN₁, ⟨ζ⟩⟩ := exists_bundle_comparison_data hY i i₁ hi₁ g d p g₁ hg₁ F F₁ m
    hmpar hm.twoCell c hc
  have hC := F.deformation.isTwoCartesian_zeroProjection F₁.deformation hsq hm hc
  obtain ⟨σ⟩ := nonempty_iso_snd F.baseDeformation.centreClosed hi₁ hg₁ hsq
  obtain ⟨ε⟩ := F.embedOverCentre
  obtain ⟨ε₁⟩ := F₁.embedOverCentre
  obtain ⟨f, hf, hfe⟩ := exists_bundle_map F.normalIsPullback hN₁ σ hC ε ε₁ ζ
    (F₁.deformation.exists_automorphism_zeroProjection hZ₁.1 hZ₁.2.2 hY'.1 hY'.2.1 rfl rfl)
  obtain ⟨f', rfl⟩ := exists_over_hom (bundleProj hW.1 F.bundle) (bundleProj hW₁.1 F₁.bundle) q f
    hf.twoCell
  exact ⟨f', hf, hfe⟩

/-- **The map of normal bundles for a commuting square.** Let `p : Z₁ ⟶ Z`, and let `F` be a refined Gysin geometry of
`i` for `g` and `F₁` one of `i₁` for `g₁`, where `i₁ ≅ i` and `g₁ ≅ p ≫ g`. For maps of the deformation spaces and of their zero
fibres that commute with the maps to `Z`, there is a map of the normal bundles which is Cartesian over
the map of the centres and commutes with the embeddings of the normal cones. -/
theorem exists_bundle_comparison_of_cell {K : Type u} [Field K]
    {Y' Y Z Z₁ : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ₁ : IsSeparatedDMFiniteType Z₁) (i i₁ : StackOver.Hom Y' Y)
    (hi₁ : Nonempty (@Iso (Y'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory i₁.left i.left)) (g : StackOver.Hom Z Y) (d : ℕ)
    (p : StackOver.Hom Z₁ Z) (g₁ : StackOver.Hom Z₁ Y)
    (hg₁ : Nonempty (@Iso (Z₁.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory g₁.left (p.left.vcomp g.left)))
    {hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i)}
    {hW₁ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g₁ i₁)}
    (F : RefinedGysinGeometry i g d hW) (F₁ : RefinedGysinGeometry i₁ g₁ d hW₁)
    (q : StackOver.Hom (StackOver.twoFibreProduct g₁ i₁) (StackOver.twoFibreProduct g i))
    (hsq : IsTwoCartesian q.left (StackOver.twoFibreProductFst g₁ i₁).left
      (StackOver.twoFibreProductFst g i).left p.left)
    (m : StackOver.Hom F₁.deformation.total F.deformation.total)
    (hmpar : m.left.vcomp F.deformation.parameter = F₁.deformation.parameter)
    (hm : Nonempty (@Iso (F₁.deformation.total.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (m.left.vcomp F.deformation.projection.left)
      (F₁.deformation.projection.left.vcomp p.left)))
    (c : StackOver.Hom (F₁.deformation.zero.toStackOver F₁.deformation.total)
      (F.deformation.zero.toStackOver F.deformation.total))
    (hc : IsTwoCartesian c.left (F₁.deformation.zero.inclusionOver F₁.deformation.total).left
      (F.deformation.zero.inclusionOver F.deformation.total).left m.left) :
    ∃ f : StackOver.Hom (bundleTotalSpace hW₁.1 F₁.bundle) (bundleTotalSpace hW.1 F.bundle),
      IsTwoCartesian f.left (bundleProj hW₁.1 F₁.bundle).left (bundleProj hW.1 F.bundle).left
        q.left ∧
      Nonempty (@Iso ((F₁.deformation.zero.toStackOver F₁.deformation.total).X.toSchPseudofunctor ⟶
          (bundleTotalSpace hW.1 F.bundle).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (c.left.vcomp F.embed.left)
        (F₁.embed.left.vcomp f.left)) := by
  obtain ⟨φ₀, hN₁, ⟨ζ⟩⟩ := exists_bundle_comparison_data hY i i₁ hi₁ g d p g₁ hg₁ F F₁ m
    hmpar hm c hc
  obtain ⟨σ⟩ := nonempty_iso_snd F.baseDeformation.centreClosed hi₁ hg₁ hsq
  obtain ⟨ε⟩ := F.embedOverCentre
  obtain ⟨ε₁⟩ := F₁.embedOverCentre
  obtain ⟨κ⟩ := F.deformation.nonempty_iso_zeroProjection F₁.deformation hsq.twoCell hm hc.twoCell
  obtain ⟨f, β, γ, hf, -⟩ := exists_bundle_map_withCell F.normalIsPullback hN₁ σ κ ε ε₁ ζ
    (F₁.deformation.exists_automorphism_zeroProjection hZ₁.1 hZ₁.2.2 hY'.1 hY'.2.1 rfl rfl)
  obtain ⟨f', rfl⟩ := exists_over_hom (bundleProj hW.1 F.bundle) (bundleProj hW₁.1 F₁.bundle) q f
    ⟨β⟩
  exact ⟨f', isTwoCartesian_of_withCell hf, ⟨γ⟩⟩

end HodgeAtoms.Stack
