module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.embedding_exists
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_vistoli_cone_equivalence.l_deformation
import HodgeAtoms.Nodes.«def».stack_layer.stack_identity_representable_with_smooth
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer

import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle

public section

open Opposite AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- A conormal quotient gives an induced embedding over the identity square
whose universal section is the tautological one. -/
theorem coneSpecialization_standardEmbedding {k : Type} [Field k]
    {W M : StackOver (Spec (CommRingCat.of k))}
    (hW : IsSeparatedDMFiniteType W) (hM : IsSeparatedDMFiniteType M)
    (w : StackOver.Hom W M) (closed : HodgeAtoms.Stack.IsClosedImmersion w.left)
    (c : ℕ) (N : StackFiniteLocallyFreeModule W.X)
    (hN : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = c)
    (ν : StackConormalSurjection w.left N) :
    ∃ G : NormalConeEmbeddingInBundle w hW c
        (stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N),
      G.IsInducedBy (𝟙 M.X.toSchPseudofunctor)
        (λ_ (show W.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from w.left) ≪≫
          (ρ_ (show W.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from w.left)).symm) ν ∧
      let N := stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N
      ∀ {Y : StackInGroupoids.{0}}
      (f : Y.toSchPseudofunctor ⟶
        (cartesianBundleSectionStack W.X (bundleSectionSheaf W.X N)).1.toSchPseudofunctor)
      (y : Pseudofunctor.CoGrothendieck Y.toSchPseudofunctor),
      G.bundle.universal.1 (op ((Pseudofunctor.CoGrothendieck.map f).obj y)) =
        (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom ((cartesianBundleSectionStack_base_eq (bundleSectionSheaf W.X N) f y).trans
            (congrArg (fun G => G.obj y)
              (Pseudofunctor.CoGrothendieck.map_comp_eq f
                (cartesianBundleSectionStack W.X (bundleSectionSheaf W.X N)).2.1))).symm).op
          (cast (congrArg (fun P => (P ⋙ CategoryTheory.forget AddCommGrpCat).obj
              (op (cartesianBundleSectionStack_base (bundleSectionSheaf W.X N) f y)))
            (bundleSectionSheaf_obj W.X N))
            (cartesianBundleSectionStack_sec (bundleSectionSheaf W.X N) f y)) := by
  let f : W.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := w.left
  let e : 𝟙 W.X.toSchPseudofunctor ≫ f ≅ f ≫ 𝟙 M.X.toSchPseudofunctor := λ_ f ≪≫ (ρ_ f).symm
  have sq : IsTwoCartesian (𝟙 W.X.toSchPseudofunctor) w.left w.left (𝟙 M.X.toSchPseudofunctor) :=
    isTwoCartesian_of_isFiberwiseEquiv (StackInGroupoids.Hom.isFiberwiseEquiv_id W.X)
      (StackInGroupoids.Hom.isFiberwiseEquiv_id M.X) e.hom.as
      (fun U => ⟨e.inv.as.app U, congrArg (fun x => x.as.app U) e.hom_inv_id,
        congrArg (fun x => x.as.app U) e.inv_hom_id⟩)
  obtain ⟨D⟩ := stackDeformationSpace_nonempty w closed hM.1
  have hD := isSeparatedDMFiniteType_deformationTotal w hM D
  obtain ⟨b, hb, cart⟩ := exists_isTwoCartesian_openPart w hM D
  have dim := openProjection_flat_pureRelativeDimension D b cart
  let E := stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N
  obtain ⟨V, hV⟩ := exists_algebraicVectorBundleTotalSpaceZeroSection_sec W.X hW.1 c E
    (fun x t => hN ((Pseudofunctor.CoGrothendieck.map (𝟙 W.X.toSchPseudofunctor)).obj x) t)
  obtain ⟨G, hG, he⟩ := exists_normalConeEmbedding_isInducedBy_for_bundle hW hM.1 e sq closed
    (stackIdentity_isRepresentableWithSmooth M.X) c N ν D hD
    (isFlatMorphismDMStacks_deformationParameter w hM D) ⟨b, hb, cart⟩ dim.1 dim.2
    (isSeparatedDMFiniteType_closedSubstack D.total hD D.zero) V hV
  refine ⟨G, hG, ?_⟩
  dsimp only
  intro Y f y
  rw [he]
  exact hV f y

end HodgeAtoms
