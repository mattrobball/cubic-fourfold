module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_normal_cone_embedding
import all HodgeAtoms.Nodes.«def».chow.refined_gysin_normal_cone_embedding

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The deformation to the normal cone of the normal-cone embedding carried by `F` is that of `F`. -/
@[simp]
theorem RefinedGysinGeometry.toNormalConeEmbeddingInBundle_deformation
    {K : Type u} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    {i : StackOver.Hom Y' Y} {g : StackOver.Hom Z Y} {d : ℕ}
    {hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i)}
    (F : RefinedGysinGeometry i g d hW) :
    F.toNormalConeEmbeddingInBundle.deformation = F.deformation := by rfl

/-- The bundle total space of the normal-cone embedding carried by `F` is that of `F`. -/
@[simp]
theorem RefinedGysinGeometry.toNormalConeEmbeddingInBundle_bundle
    {K : Type u} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    {i : StackOver.Hom Y' Y} {g : StackOver.Hom Z Y} {d : ℕ}
    {hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i)}
    (F : RefinedGysinGeometry i g d hW) :
    F.toNormalConeEmbeddingInBundle.bundle = F.bundle := by rfl

/-- The embedding of the zero fibre into the bundle of the normal-cone embedding carried by `F` is that of `F`. -/
@[simp]
theorem RefinedGysinGeometry.toNormalConeEmbeddingInBundle_embed
    {K : Type u} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    {i : StackOver.Hom Y' Y} {g : StackOver.Hom Z Y} {d : ℕ}
    {hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i)}
    (F : RefinedGysinGeometry i g d hW) :
    F.toNormalConeEmbeddingInBundle.embed = F.embed := by rfl

end HodgeAtoms.Stack
