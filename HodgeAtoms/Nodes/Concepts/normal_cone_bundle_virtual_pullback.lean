module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.normal_cone_embedding_in_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin
public import HodgeAtoms.Nodes.def.chow.deformation_specialization

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

/-- Ordinary virtual pullback with the given embedding of the normal cone in a
rank-r bundle. The closed immersion itself may have arbitrary codimension. This is the one
provider of the composition: refined Gysin pullback is its value on the embedding carried by a
refined Gysin diagram. -/
@[blueprint "normal_cone_bundle_virtual_pullback"]
def normalConeBundleVirtualPullback {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    {hW : IsSeparatedDMFiniteType W} {r : ℕ} {E : StackFiniteLocallyFreeModule W.X}
    (G : NormalConeEmbeddingInBundle w hW r E) (hZ : IsSeparatedDMFiniteType Z) (a : ℤ) :
    rationalChowGroup Z.X a →ₗ[ℚ] rationalChowGroup W.X (a - (r : ℤ)) :=
  let N := bundleTotalSpace hW.1 G.bundle
  rationalChowZeroSectionGysin W hW r E G.bundle G.bundleFinite G.bundleFlat G.bundleDim
      (a - (r : ℤ)) ∘ₗ
    rationalChowReindex (X := N.X) (Int.sub_add_cancel a (r : ℤ)).symm ∘ₗ
    chowProperPushforward k a G.coneFinite G.bundleFinite G.embed G.embedProper ∘ₗ
    stackDeformationSpecialization G.deformation hZ G.deformationFinite
      G.parameterFlat G.openFlat G.openDim a

end HodgeAtoms.Stack
