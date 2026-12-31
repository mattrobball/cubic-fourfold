module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.normal_cone_embedding_in_bundle
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.normalModule

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The normal-cone embedding carried by a refined Gysin diagram: its deformation, the total space
of its pulled-back normal bundle, and its embedding of the cone. The body is exposed because
the types of the embedding and of its properties depend on the deformation and bundle fields. -/
@[blueprint "refined_gysin_normal_cone_embedding", expose]
def RefinedGysinGeometry.toNormalConeEmbeddingInBundle {K : Type u} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    {i : StackOver.Hom Y' Y} {g : StackOver.Hom Z Y} {d : ℕ}
    {hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i)}
    (F : RefinedGysinGeometry i g d hW) :
    NormalConeEmbeddingInBundle (StackOver.twoFibreProductFst g i) hW d F.normalModule where
  deformation := F.deformation
  deformationFinite := F.deformationFinite
  parameterFlat := F.parameterFlat
  openProduct := F.openProduct
  openFlat := F.openFlat
  openDim := F.openDim
  coneFinite := F.coneFinite
  bundle := F.bundle
  bundleFinite := F.normalFinite
  bundleFlat := F.normalFlat
  bundleDim := F.normalDim
  embed := F.embed
  embedClosed := F.embedClosed
  embedProper := F.embedProper
  overCentre := F.embedOverCentre

end HodgeAtoms.Stack
