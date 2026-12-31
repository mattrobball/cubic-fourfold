module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsConormalChartCompatible
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u






/-- The geometric data for refined Gysin pullback over a general base scheme `B`. The zero fibre
of the deformation of `i : Y' ⟶ Y` carries a rank-`d` vector-bundle structure over `Y'` identified
with the normal bundle via the canonical conormal/graded-algebra isomorphism, `N` is the total space
of its pullback to `W = Z ×_Y Y'` with the canonical bundle-pullback morphism to `N₀`, and via
`IsConormalChartCompatible` there exist covering compatible representable étale surjective scheme
charts of `Y` and `Z` over `B` pulling back `i` and `p₁` to a Cartesian square of closed immersions
of schemes, while on every étale scheme chart of `Y` and every compatible étale scheme chart of `Z`
the identification `N₀ → C₀` and cone embedding `C → N` agree with the canonical conormal and
relative-spectrum base-change morphisms. -/
@[blueprint "refined_gysin_geometry"]
structure RefinedGysinGeometry {B : Scheme.{u}}
    {Y' Y Z : StackOver B}
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y) (d : ℕ)
    (hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i)) where
  deformation : StackDeformationSpace (StackOver.twoFibreProductFst g i)
  baseDeformation : StackDeformationSpace i
  deformationFinite : IsSeparatedDMFiniteType deformation.total
  parameterFlat : IsFlatMorphismDMStacks deformation.parameter
  openProduct :
    let G := (𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)
    let U := (deformation.zero.openComplement deformation.total).1
    let j := (deformation.zero.openComplement deformation.total).2
    ∃ b : StackInGroupoids.Hom U.X (schemeStack G.toScheme),
      b.vcomp (schemeStackMap G.ι) = j.left.vcomp deformation.parameter ∧
      IsTwoCartesian deformation.openProjection.left b Z.toBase
        (schemeStackMap (G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B)))
  openFlat : IsFlatMorphismDMStacks deformation.openProjection.left
  openDim : IsPureRelativeDimensionDMStacks deformation.openProjection.left 1
  coneFinite : IsSeparatedDMFiniteType (deformation.zero.toStackOver deformation.total)
  baseCentreDM : IsDeligneMumford Y'.X
  baseNormalModule : StackFiniteLocallyFreeModule Y'.X
  baseBundle : AlgebraicVectorBundleTotalSpaceZeroSection Y'.X baseCentreDM d baseNormalModule
  baseNormalToCone : StackOver.Hom (bundleTotalSpace baseCentreDM baseBundle)
    (baseDeformation.zero.toStackOver baseDeformation.total)
  baseNormalIsCone : IsTwoCartesian baseNormalToCone.left
    (bundleProj baseCentreDM baseBundle).left
    baseDeformation.zeroProjection.left
    (Pseudofunctor.StrongTrans.id Y'.X.toSchPseudofunctor)
  bundle : AlgebraicVectorBundleTotalSpaceZeroSection
    (StackOver.twoFibreProduct g i).X hW.1 d
    (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductSnd g i).left baseNormalModule)
  normalFinite : IsSeparatedDMFiniteType (bundleTotalSpace hW.1 bundle)
  normalFlat : IsFlatMorphismDMStacks (bundleProj hW.1 bundle).left
  normalDim : IsPureRelativeDimensionDMStacks (bundleProj hW.1 bundle).left d
  pullbackBundleMap : StackOver.Hom (bundleTotalSpace hW.1 bundle)
    (bundleTotalSpace baseCentreDM baseBundle)
  pullbackBundleUniversal :
    let N := (bundleTotalSpace hW.1 bundle).X.toSchPseudofunctor
    let f : N ⟶ Y'.X.toSchPseudofunctor :=
      pullbackBundleMap.left.vcomp baseBundle.proj
    let f' : N ⟶ Y'.X.toSchPseudofunctor :=
      bundle.proj.vcomp (StackOver.twoFibreProductSnd g i).left
    ∃ α : f ≅ f',
      ∀ y : Pseudofunctor.CoGrothendieck (bundleTotalSpace hW.1 bundle).X.toSchPseudofunctor,
        let φ : (Pseudofunctor.CoGrothendieck.map (StackOver.twoFibreProductSnd g i).left).obj
            ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj y) ⟶
            (Pseudofunctor.CoGrothendieck.map baseBundle.proj).obj
              ((Pseudofunctor.CoGrothendieck.map pullbackBundleMap.left).obj y) :=
          (Pseudofunctor.CoGrothendieck.mapCompIso bundle.proj
            (StackOver.twoFibreProductSnd g i).left).inv.app y ≫
          (totalModificationComponent α.symm y).hom ≫
          (Pseudofunctor.CoGrothendieck.mapCompIso pullbackBundleMap.left
            baseBundle.proj).hom.app y
        (baseNormalModule.carrier.val.map φ.op).hom
          (baseBundle.universal.1
            (op ((Pseudofunctor.CoGrothendieck.map pullbackBundleMap.left).obj y))) =
          bundle.universal.1 (op y)
  toOriginalCone : StackOver.Hom (bundleTotalSpace hW.1 bundle)
    (baseDeformation.zero.toStackOver baseDeformation.total)
  toOriginalConeFactor :
    let N := (bundleTotalSpace hW.1 bundle).X.toSchPseudofunctor
    let C₀ := (baseDeformation.zero.toStackOver baseDeformation.total).X.toSchPseudofunctor
    let f : N ⟶ C₀ := pullbackBundleMap.left.vcomp baseNormalToCone.left
    let f' : N ⟶ C₀ := toOriginalCone.left
    Nonempty (f ≅ f')
  normalIsPullback : IsTwoCartesian toOriginalCone.left (bundleProj hW.1 bundle).left
    baseDeformation.zeroProjection.left (StackOver.twoFibreProductSnd g i).left
  deformationMap : StackOver.Hom deformation.total baseDeformation.total
  deformationParameter :
    deformationMap.left.vcomp baseDeformation.parameter = deformation.parameter
  deformationProjection :
    let D := deformation.total.X.toSchPseudofunctor
    let f : D ⟶ Y.X.toSchPseudofunctor :=
      deformationMap.left.vcomp baseDeformation.projection.left
    let f' : D ⟶ Y.X.toSchPseudofunctor := deformation.projection.left.vcomp g.left
    Nonempty (f ≅ f')
  embed : StackOver.Hom (deformation.zero.toStackOver deformation.total)
    (bundleTotalSpace hW.1 bundle)
  embedClosed : IsClosedImmersion embed.left
  embedProper : IsProperMorphismDMStacks coneFinite normalFinite embed
  embedOverCentre :
    let C := (deformation.zero.toStackOver deformation.total).X.toSchPseudofunctor
    let W := (StackOver.twoFibreProduct g i).X.toSchPseudofunctor
    let f : C ⟶ W := embed.left.vcomp (bundleProj hW.1 bundle).left
    let f' : C ⟶ W := deformation.zeroProjection.left
    Nonempty (f ≅ f')
  embedIsSpecialFibre :
    let C := (deformation.zero.toStackOver deformation.total).X.toSchPseudofunctor
    let D := baseDeformation.total.X.toSchPseudofunctor
    let f : C ⟶ D := (embed.left.vcomp toOriginalCone.left).vcomp
      (baseDeformation.zero.inclusionOver baseDeformation.total).left
    let f' : C ⟶ D := (deformation.zero.inclusionOver deformation.total).left.vcomp
      deformationMap.left
    Nonempty (f ≅ f')
  chartConormalCompatibility :
    IsConormalChartCompatible i g hW deformation baseDeformation baseCentreDM
      baseNormalModule baseBundle baseNormalToCone bundle embed


end HodgeAtoms.Stack
