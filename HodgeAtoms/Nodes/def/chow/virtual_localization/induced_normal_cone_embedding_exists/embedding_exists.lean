module
public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
public import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding.is_induced_by.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartClauseAux
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.l2Bridge
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.pointArrowLift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.induced_cone_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion

/-!
# Normal cone embeddings induced by a surjection to the conormal sheaf
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The induced normal cone embedding can be chosen with any prescribed total space of the pulled-back bundle whose universal section is the tautological section. -/
theorem exists_normalConeEmbedding_isInducedBy_for_bundle {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    (hW : IsSeparatedDMFiniteType W) (hZ : IsDeligneMumford Z.X)
    {F X : StackInGroupoids.{u}} {f : StackInGroupoids.Hom F X} {pW : StackInGroupoids.Hom W.X F}
    {pZ : StackInGroupoids.Hom Z.X X}
    (cell : (show W.X.toSchPseudofunctor ⟶ F.toSchPseudofunctor from pW) ≫
        (show F.toSchPseudofunctor ⟶ X.toSchPseudofunctor from f) ≅
      (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ X.toSchPseudofunctor from pZ))
    (hsq : IsTwoCartesian pW w.left f pZ) (hw : IsClosedImmersion w.left)
    (hpZ : IsRepresentableWith (HoldsViaSome @Smooth) pZ) (r : ℕ) (N : StackFiniteLocallyFreeModule F)
    (q : StackConormalSurjection f N) (D : StackDeformationSpace w)
    (hD : IsSeparatedDMFiniteType D.total) (hpar : IsFlatMorphismDMStacks D.parameter)
    (hprod : let B := Spec (CommRingCat.of k)
      let G := (𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)
      let U := (D.zero.openComplement D.total).1
      let j := (D.zero.openComplement D.total).2
      ∃ b : StackInGroupoids.Hom U.X (schemeStack G.toScheme),
        b.vcomp (schemeStackMap G.ι) = j.left.vcomp D.parameter ∧
        IsTwoCartesian D.openProjection.left b Z.toBase
          (schemeStackMap (G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B))))
    (hflat : IsFlatMorphismDMStacks D.openProjection.left)
    (hdim : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (hcone : IsSeparatedDMFiniteType (D.zero.toStackOver D.total))
    (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 r (stackFiniteLocallyFree_pullback pW N))
    (hVsec : ∀ {Y : StackInGroupoids.{u}}
      (f : Y.toSchPseudofunctor ⟶
        (cartesianBundleSectionStack W.X (bundleSectionSheaf W.X (stackFiniteLocallyFree_pullback pW N))).1.toSchPseudofunctor)
      (y : Pseudofunctor.CoGrothendieck Y.toSchPseudofunctor),
      V.universal.1 (op ((Pseudofunctor.CoGrothendieck.map f).obj y)) =
        ((stackFiniteLocallyFree_pullback pW N).carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom ((cartesianBundleSectionStack_base_eq (bundleSectionSheaf W.X (stackFiniteLocallyFree_pullback pW N)) f y).trans
            (congrArg (fun G => G.obj y)
              (Pseudofunctor.CoGrothendieck.map_comp_eq f
                (cartesianBundleSectionStack W.X (bundleSectionSheaf W.X (stackFiniteLocallyFree_pullback pW N))).2.1))).symm).op
          (cast (congrArg (fun P => (P ⋙ CategoryTheory.forget AddCommGrpCat).obj
              (op (cartesianBundleSectionStack_base (bundleSectionSheaf W.X (stackFiniteLocallyFree_pullback pW N)) f y)))
            (bundleSectionSheaf_obj W.X (stackFiniteLocallyFree_pullback pW N)))
            (cartesianBundleSectionStack_sec (bundleSectionSheaf W.X (stackFiniteLocallyFree_pullback pW N)) f y))) :
    ∃ G : NormalConeEmbeddingInBundle w hW r (stackFiniteLocallyFree_pullback pW N),
      G.IsInducedBy pZ cell q ∧ G.bundle = V := by
  obtain ⟨embed, hcl, hover, hind⟩ := exists_coneMap_inducedBy_for_bundle hZ hW.1 cell hsq hw hpZ r N q D V hVsec
  have hV := bundleTotalSpace_isSeparatedDMFiniteType_overBase W hW r _ V
  have hπ := bundleProjection_flatPureRelativeDimension_overBase W hW r _ V
  let G : NormalConeEmbeddingInBundle w hW r (stackFiniteLocallyFree_pullback pW N) :=
    { deformation := D
      deformationFinite := hD
      parameterFlat := hpar
      openProduct := hprod
      openFlat := hflat
      openDim := hdim
      coneFinite := hcone
      bundle := V
      bundleFinite := hV
      bundleFlat := hπ.1
      bundleDim := hπ.2
      embed := embed
      embedClosed := hcl
      embedProper := isProperMorphismDMStacks_of_isClosedImmersion hcone hV embed hcl
      overCentre := ⟨eqToIso hover⟩ }
  refine ⟨G, (G.isInducedBy_iff pZ cell q).2 ?_, rfl⟩
  let χ : @Iso ((G.deformation.zero.toStackOver G.deformation.total).X.toSchPseudofunctor ⟶
      W.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (G.embed.left.vcomp G.bundle.proj)
      G.deformation.zeroProjection.left := eqToIso hover
  let hcomm : @Iso ((G.deformation.zero.toStackOver G.deformation.total).X.toSchPseudofunctor ⟶
      Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (G.deformation.zeroProjection.left.vcomp w.left)
      ((G.deformation.zero.inclusionOver G.deformation.total).left.vcomp
        G.deformation.projection.left) := Classical.choice D.zeroProjection_comm
  refine ⟨χ, hcomm, ?_⟩
  intro B hB j hj A hA a b h sq
  obtain ⟨s, dB, cB, ⟨h₁, h₂, h₃, h₄, _h₅⟩, m, hm, h₆, -,
    hsrcEq, δ, cTerm, hδ, hc, hEq⟩ :=
    hind B hB j hj A hA a b h sq
  let g0 : (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left ⟶ B.T :=
    (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
      (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)
  obtain ⟨σ, hσ⟩ := exists_iso_pointArrow_eval
    (D := Z.X)
    (P := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)
    (U := B.T)
    (j := dB.vcomp D.projection.left) (j' := B.t)
    cTerm g0 hc
  obtain ⟨θ, hθc⟩ := exists_iso_pointArrow_eval
    (D := D.total.X)
    (P := (Over.mk B.immersion.normalConeToBase).left)
    (U := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)
    (j := cB.vcomp (D.zero.inclusionOver D.total).left) (j' := dB)
    δ s hδ
  let fChart : schemePointObject (j.vcomp w.left) ⟶ schemePointObject B.t :=
    (Pseudofunctor.CoGrothendieck.map w.left).map (pointIso B j hj).hom ≫ B.arrow
  have hfChart_base : fChart.base = B.immersion := by
    have hbase : ((Pseudofunctor.CoGrothendieck.map w.left).map
        (pointIso B j hj).hom).base = 𝟙 B.u.base := by
      rw [Pseudofunctor.CoGrothendieck.map_map_base]
      exact pointIso_hom_base B j hj
    change ((Pseudofunctor.CoGrothendieck.map w.left).map
      (pointIso B j hj).hom ≫ B.arrow).base = B.immersion
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, hbase]
    exact Category.id_comp B.immersion
  obtain ⟨eChart, heChart⟩ := exists_iso_pointArrow_eval
    (D := Z.X) (P := B.u.base) (U := B.T)
    (j := j.vcomp w.left) (j' := B.t) fChart B.immersion hfChart_base
  let chartComparison : @Iso ((schemeStack B.u.base).toSchPseudofunctor ⟶
        Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap B.immersion).vcomp B.t)
      (j.vcomp w.left) := eChart.symm
  obtain ⟨τ, hEqτ⟩ := exists_chartClauseEquation_of_schemeStack_lift
    (w := w.left) hcomm B j s dB cB
    (isCanonicalDeformationSpecialFibre_hsg B.immersion s h₁)
    chartComparison σ θ
    (fun S => isClosedImmersion_fibrewise_fullyFaithful w.left hw S)
  refine ⟨chartComparison, s, dB, cB, h₁,
    isCanonicalDeformationSpecialFibre_hsg B.immersion s h₁, h₂, h₃, h₄, ?_⟩
  refine ⟨m, hm, h₆, ?_⟩
  refine chartClauseCompatible_of_chartClauseEquation χ hcomm B j hj s dB cB
    (isCanonicalDeformationSpecialFibre_hsg B.immersion s h₁)
    chartComparison m hm ((chartComparisonEq_iff B j hj chartComparison).2 (by
      simpa [chartComparison, fChart] using heChart))
    σ θ τ hEqτ ?_
  -- compare m and the canonical arrow using the image under w and the chart arrow
  apply eq_of_map_comp_chartArrow_eq B
  rw [hEq]
  exact chartClause_canonicalArrow_eq χ hcomm B j hj s dB cB
    (isCanonicalDeformationSpecialFibre_hsg B.immersion s h₁)
    chartComparison σ θ τ hEqτ hsrcEq δ cTerm hθc hσ heChart hover rfl

/-- **Existence of the induced normal cone embedding.** Let `w` be the base change of a closed immersion `f`
along a smooth morphism, let `q` be a surjection from the dual of a bundle `N` to the conormal sheaf of `f`,
and let `D` be a deformation space of `w` with the usual geometry: it is separated Deligne–Mumford of finite
type and flat over the parameter line, its open part is the product with the punctured line, and its zero
fibre is separated of finite type. Then the pullback of `N` has a normal cone embedding induced by `q`. -/
theorem exists_normalConeEmbedding_isInducedBy {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    (hW : IsSeparatedDMFiniteType W) (hZ : IsDeligneMumford Z.X)
    {F X : StackInGroupoids.{u}} {f : StackInGroupoids.Hom F X} {pW : StackInGroupoids.Hom W.X F}
    {pZ : StackInGroupoids.Hom Z.X X}
    (cell : (show W.X.toSchPseudofunctor ⟶ F.toSchPseudofunctor from pW) ≫
        (show F.toSchPseudofunctor ⟶ X.toSchPseudofunctor from f) ≅
      (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ X.toSchPseudofunctor from pZ))
    (hsq : IsTwoCartesian pW w.left f pZ) (hw : IsClosedImmersion w.left)
    (hpZ : IsRepresentableWith (HoldsViaSome @Smooth) pZ) (r : ℕ) (N : StackFiniteLocallyFreeModule F)
    (hN : ∀ (x : F.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = r)
    (q : StackConormalSurjection f N) (D : StackDeformationSpace w)
    (hD : IsSeparatedDMFiniteType D.total) (hpar : IsFlatMorphismDMStacks D.parameter)
    (hprod : let B := Spec (CommRingCat.of k)
      let G := (𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)
      let U := (D.zero.openComplement D.total).1
      let j := (D.zero.openComplement D.total).2
      ∃ b : StackInGroupoids.Hom U.X (schemeStack G.toScheme),
        b.vcomp (schemeStackMap G.ι) = j.left.vcomp D.parameter ∧
        IsTwoCartesian D.openProjection.left b Z.toBase
          (schemeStackMap (G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B))))
    (hflat : IsFlatMorphismDMStacks D.openProjection.left)
    (hdim : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (hcone : IsSeparatedDMFiniteType (D.zero.toStackOver D.total)) :
    ∃ G : NormalConeEmbeddingInBundle w hW r (stackFiniteLocallyFree_pullback pW N),
      G.IsInducedBy pZ cell q := by
  obtain ⟨V, hv⟩ := exists_algebraicVectorBundleTotalSpaceZeroSection_sec W.X hW.1 r
    (stackFiniteLocallyFree_pullback pW N) (fun x t => hN ((Pseudofunctor.CoGrothendieck.map pW).obj x) t)
  obtain ⟨G, hG, _⟩ := exists_normalConeEmbedding_isInducedBy_for_bundle hW hZ cell hsq hw hpZ r N q D
    hD hpar hprod hflat hdim hcone V hv
  exact ⟨G, hG⟩

end HodgeAtoms.Stack
