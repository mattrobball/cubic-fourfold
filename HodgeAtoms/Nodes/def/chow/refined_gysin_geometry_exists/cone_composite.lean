module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.RefinedGysinGeometry
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The composite of the cone comparison map with a 2-Cartesian pullback map is the map to the
original normal cone, and it sits in the pasted 2-Cartesian square over the base projection. -/
theorem exists_toOriginalCone_coneComparison
    {B : Scheme.{u}} {Y' Y Z : StackOver B}
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y)
    (hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
    (hY' : IsDeligneMumford Y'.X)
    {d : ℕ} (D₀ : StackDeformationSpace i)
    (N : StackFiniteLocallyFreeModule Y'.X)
    (baseBundle : AlgebraicVectorBundleTotalSpaceZeroSection Y'.X hY' d N)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection
      (StackOver.twoFibreProduct g i).X hW.1 d
      (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductSnd g i).left N))
    (baseNormalToCone : StackOver.Hom (bundleTotalSpace hY' baseBundle)
      (D₀.zero.toStackOver D₀.total))
    (hbaseNormalIsCone : IsTwoCartesian baseNormalToCone.left
      (bundleProj hY' baseBundle).left
      D₀.zeroProjection.left
      (Pseudofunctor.StrongTrans.id Y'.X.toSchPseudofunctor))
    (pullbackMap : StackOver.Hom (bundleTotalSpace hW.1 bundle)
      (bundleTotalSpace (W := Y') hY' baseBundle))
    (hpullbackCart : IsTwoCartesian pullbackMap.left
      (bundleProj hW.1 bundle).left
      (bundleProj (W := Y') hY' baseBundle).left
      (StackOver.twoFibreProductSnd g i).left) :
    ∃ toOriginalCone : StackOver.Hom (bundleTotalSpace hW.1 bundle)
        (D₀.zero.toStackOver D₀.total),
      IsTwoCartesian toOriginalCone.left
        (bundleProj hW.1 bundle).left
        D₀.zeroProjection.left
        (StackOver.twoFibreProductSnd g i).left ∧
      Nonempty (@Iso ((bundleTotalSpace hW.1 bundle).X.toSchPseudofunctor ⟶
          (D₀.zero.toStackOver D₀.total).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (pullbackMap.left.vcomp baseNormalToCone.left)
        toOriginalCone.left) := by
  let p₂ := StackOver.twoFibreProductSnd g i
  have hw_base : baseNormalToCone.left.vcomp (D₀.zero.toStackOver D₀.total).toBase =
      (bundleTotalSpace (W := Y') hY' baseBundle).toBase :=
    Over.w baseNormalToCone
  have hw_pull : pullbackMap.left.vcomp (bundleTotalSpace (W := Y') hY' baseBundle).toBase =
      (bundleTotalSpace hW.1 bundle).toBase :=
    Over.w pullbackMap
  have hbase :
      (pullbackMap.left.vcomp baseNormalToCone.left).vcomp
          (D₀.zero.toStackOver D₀.total).toBase =
        (bundleTotalSpace hW.1 bundle).toBase := by
    rw [← vcomp_assoc_schemeStack pullbackMap.left baseNormalToCone.left
      (D₀.zero.toStackOver D₀.total).toBase, hw_base, hw_pull]
  let toOriginalCone : StackOver.Hom (bundleTotalSpace hW.1 bundle)
      (D₀.zero.toStackOver D₀.total) :=
    Over.homMk (pullbackMap.left.vcomp baseNormalToCone.left) hbase
  have hpaste : IsTwoCartesian toOriginalCone.left
      (bundleProj hW.1 bundle).left
      D₀.zeroProjection.left
      (p₂.left.vcomp (Pseudofunctor.StrongTrans.id Y'.X.toSchPseudofunctor)) :=
    isTwoCartesian_paste_left
      (hcart := hbaseNormalIsCone) (hapex := hpullbackCart) rfl rfl
  let F0 : SchPseudofunctor.{u} :=
    (StackOver.twoFibreProduct g i).toOver.left.toSchPseudofunctor
  let F1 : SchPseudofunctor.{u} := Y'.X.toSchPseudofunctor
  letI : Category (F0 ⟶ F1) := Pseudofunctor.StrongTrans.homCategory
  have hright : (p₂.left.vcomp (Pseudofunctor.StrongTrans.id Y'.X.toSchPseudofunctor)) ≅
      p₂.left :=
    Bicategory.rightUnitor (B := SchPseudofunctor.{u}) p₂.left
  have hcart : IsTwoCartesian toOriginalCone.left
      (bundleProj hW.1 bundle).left
      D₀.zeroProjection.left
      p₂.left :=
    isTwoCartesian_of_iso_bottom hright hpaste
  exact ⟨toOriginalCone, hcart, ⟨Iso.refl _⟩⟩

end HodgeAtoms.Stack
