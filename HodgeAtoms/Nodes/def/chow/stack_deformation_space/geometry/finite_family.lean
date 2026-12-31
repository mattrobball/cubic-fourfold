module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.RefinedGysinGeometry
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.total_finite
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.parameter_flat
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.complement_product
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.open_flat_dim

/-!
# The deformation to the normal cone of a closed immersion of stacks

A closed immersion into a separated Deligne–Mumford stack of finite type over a field has a
deformation space which is a flat family over the line, separated and of finite type, with
separated zero fibre of finite type and with constant punctured part.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A closed immersion `w : W ⟶ Z` into a separated Deligne–Mumford stack of finite type has a
deformation space whose total space and zero fibre are separated Deligne–Mumford of finite type,
which is flat over the line, and whose punctured part is the product of `Z` with the punctured line,
flat of pure relative dimension one over `Z`. -/
theorem exists_finiteDeformationFamily {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} (w : StackOver.Hom W Z)
    (hw : IsClosedImmersion w.left) (hZ : IsSeparatedDMFiniteType Z) :
    ∃ D : StackDeformationSpace w,
      IsSeparatedDMFiniteType D.total ∧
      IsFlatMorphismDMStacks D.parameter ∧
      (let G := (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k))).basicOpen
        (AffineSpace.coord (Spec (CommRingCat.of k)) PUnit.unit)
       let U := (D.zero.openComplement D.total).1
       let j := (D.zero.openComplement D.total).2
       ∃ b : StackInGroupoids.Hom U.X (schemeStack G.toScheme),
         b.vcomp (schemeStackMap G.ι) = j.left.vcomp D.parameter ∧
         IsTwoCartesian D.openProjection.left b Z.toBase
           (schemeStackMap (G.ι ≫ (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k)) ↘
             Spec (CommRingCat.of k))))) ∧
      IsFlatMorphismDMStacks D.openProjection.left ∧
      IsPureRelativeDimensionDMStacks D.openProjection.left 1 ∧
      IsSeparatedDMFiniteType (D.zero.toStackOver D.total) := by
  obtain ⟨D⟩ := stackDeformationSpace_nonempty w hw hZ.1
  have hD : IsSeparatedDMFiniteType D.total := isSeparatedDMFiniteType_deformationTotal w hZ D
  obtain ⟨b, hb, hsq⟩ := exists_isTwoCartesian_openPart w hZ D
  obtain ⟨h1, h2⟩ := openProjection_flat_pureRelativeDimension D b hsq
  exact ⟨D, hD, isFlatMorphismDMStacks_deformationParameter w hZ D, ⟨b, hb, hsq⟩, h1, h2,
    isSeparatedDMFiniteType_closedSubstack D.total hD D.zero⟩

end HodgeAtoms.Stack
