module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».chow.refined_gysin_normal_cone_embedding.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.assembly_helpers

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pulling the virtual pullback of `x` back to the bundle gives the pushforward of the
specialization of `x`. -/
theorem flatPullback_normalConeBundleVirtualPullback {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    {hW : IsSeparatedDMFiniteType W} {r : ℕ} {E : StackFiniteLocallyFreeModule W.X}
    (G : NormalConeEmbeddingInBundle w hW r E) (hZ : IsSeparatedDMFiniteType Z) (a : ℤ)
    (x : rationalChowGroup Z.X a) :
    rationalChowFlatPullback G.bundleFinite hW (bundleProj hW.1 G.bundle) G.bundleFlat r
        G.bundleDim (a - (r : ℤ)) (normalConeBundleVirtualPullback G hZ a x) =
      rationalChowReindex (Int.sub_add_cancel a (r : ℤ)).symm
        (chowProperPushforward k a G.coneFinite G.bundleFinite G.embed G.embedProper
          (stackDeformationSpecialization G.deformation hZ G.deformationFinite G.parameterFlat
            G.openFlat G.openDim a x)) :=
  rationalChowFlatPullback_rationalChowZeroSectionGysin W hW r E G.bundle G.bundleFinite
    G.bundleFlat G.bundleDim (a - (r : ℤ)) _

/-- Pulling the refined Gysin map of a refined Gysin diagram back to its normal bundle gives
the pushforward of the deformation specialization. -/
theorem rationalChowReindex_flatPullback_gysin {K : Type u} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    {i : StackOver.Hom Y' Y} {g : StackOver.Hom Z Y} {d : ℕ}
    {hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i)}
    (F : RefinedGysinGeometry i g d hW) (hZ : IsSeparatedDMFiniteType Z) (a : ℤ)
    (x : rationalChowGroup Z.X a) :
    rationalChowReindex (X := (bundleTotalSpace hW.1 F.bundle).X) (Int.sub_add_cancel a d)
      (rationalChowFlatPullback F.normalFinite hW (bundleProj hW.1 F.bundle)
        F.normalFlat d F.normalDim (a - (d : ℤ)) (F.gysin hZ a x)) =
      chowProperPushforward K a F.coneFinite F.normalFinite F.embed F.embedProper
        (stackDeformationSpecialization F.deformation hZ F.deformationFinite F.parameterFlat
          F.openFlat F.openDim a x) := by
  let e : a - (d : ℤ) + (d : ℤ) = a := Int.sub_add_cancel a (d : ℤ)
  have h := flatPullback_normalConeBundleVirtualPullback
    F.toNormalConeEmbeddingInBundle hZ a x
  calc
    rationalChowReindex (X := (bundleTotalSpace hW.1 F.bundle).X) e
        (rationalChowFlatPullback F.normalFinite hW (bundleProj hW.1 F.bundle)
          F.normalFlat d F.normalDim (a - (d : ℤ)) (F.gysin hZ a x))
        = rationalChowReindex (X := (bundleTotalSpace hW.1 F.bundle).X) e
            (rationalChowReindex (X := (bundleTotalSpace hW.1 F.bundle).X) e.symm
              (chowProperPushforward K a F.coneFinite F.normalFinite F.embed F.embedProper
                (stackDeformationSpecialization F.deformation hZ F.deformationFinite
                  F.parameterFlat F.openFlat F.openDim a x))) := by
          exact congrArg (rationalChowReindex (X := (bundleTotalSpace hW.1 F.bundle).X) e) h
    _ = chowProperPushforward K a F.coneFinite F.normalFinite F.embed F.embedProper
          (stackDeformationSpecialization F.deformation hZ F.deformationFinite
            F.parameterFlat F.openFlat F.openDim a x) := by
          rw [rationalChowReindex_trans]
          exact rationalChowReindex_rfl _

end HodgeAtoms.Stack
