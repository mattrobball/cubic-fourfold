module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

/-- The geometric input to specialization followed by the zero-section
pullback of a bundle containing the normal cone of a closed immersion. -/
@[blueprint "normal_cone_embedding_in_bundle"]
structure NormalConeEmbeddingInBundle {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} (w : StackOver.Hom W Z)
    (hW : IsSeparatedDMFiniteType W) (r : ℕ) (E : StackFiniteLocallyFreeModule W.X) where
  deformation : StackDeformationSpace w
  deformationFinite : IsSeparatedDMFiniteType deformation.total
  parameterFlat : IsFlatMorphismDMStacks deformation.parameter
  openProduct :
    let B := Spec (CommRingCat.of k)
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
  bundle : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 r E
  bundleFinite : IsSeparatedDMFiniteType (bundleTotalSpace hW.1 bundle)
  bundleFlat : IsFlatMorphismDMStacks (bundleProj hW.1 bundle).left
  bundleDim : IsPureRelativeDimensionDMStacks (bundleProj hW.1 bundle).left r
  embed : StackOver.Hom (deformation.zero.toStackOver deformation.total)
    (bundleTotalSpace hW.1 bundle)
  embedClosed : IsClosedImmersion embed.left
  embedProper : IsProperMorphismDMStacks coneFinite bundleFinite embed
  overCentre :
    let C := (deformation.zero.toStackOver deformation.total).X.toSchPseudofunctor
    let f : C ⟶ W.X.toSchPseudofunctor := embed.left.vcomp (bundleProj hW.1 bundle).left
    let g : C ⟶ W.X.toSchPseudofunctor := deformation.zeroProjection.left
    Nonempty (f ≅ g)

end HodgeAtoms.Stack
