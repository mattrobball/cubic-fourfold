module

public import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_exists.embedding_exists
public import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_public.bundleProj
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_vistoli_cone_equivalence.l_deformation
import HodgeAtoms.Nodes.def.chow.equivariant_chow_mixed_functoriality_public.property_transfer

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- A smooth inverse image of the zero section inherits the prescribed conormal
embedding, with the chosen comparison cell and the original quotient bundle. -/
theorem coneSpecialization_subbundleEmbedding {k : Type} [Field k]
    {W Z M : StackOver (Spec (CommRingCat.of k))}
    (hW : IsSeparatedDMFiniteType W) (hZ : IsSeparatedDMFiniteType Z)
    (hM : IsSeparatedDMFiniteType M)
    {r : ℕ} {Q : StackFiniteLocallyFreeModule W.X}
    (D : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 r Q)
    (π : StackOver.Hom Z W) (i : StackOver.Hom Z M)
    (b : StackOver.Hom M (bundleTotalSpace hW.1 D))
    (hi : Stack.IsClosedImmersion i.left)
    (sq : IsTwoCartesian π.left i.left D.zero b.left)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Z.X.toSchPseudofunctor) (G := D.total.toSchPseudofunctor))
        (π.left.vcomp D.zero) (i.left.vcomp b.left))
    (hb : IsRepresentableWith (HoldsViaSome @Smooth) b.left)
    (ξ : StackConormalSurjection D.zero Q) :
    ∃ I : NormalConeEmbeddingInBundle i hZ r (stackFiniteLocallyFree_pullback π.left Q),
      I.IsInducedBy b.left cell ξ := by
  obtain ⟨T⟩ := stackDeformationSpace_nonempty i hi hM.1
  have hT := isSeparatedDMFiniteType_deformationTotal i hM T
  obtain ⟨a, ha, cart⟩ := exists_isTwoCartesian_openPart i hM T
  have dim := openProjection_flat_pureRelativeDimension T a cart
  exact exists_normalConeEmbedding_isInducedBy hZ hM.1 cell sq hi hb r Q D.rank_eq ξ T hT
    (isFlatMorphismDMStacks_deformationParameter i hM T) ⟨a, ha, cart⟩ dim.1 dim.2
    (isSeparatedDMFiniteType_closedSubstack T.total hT T.zero)

end HodgeAtoms
