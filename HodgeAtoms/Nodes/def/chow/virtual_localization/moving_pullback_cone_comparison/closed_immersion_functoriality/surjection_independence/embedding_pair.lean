module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.is_two_cartesian_with_cell_of_is_fiberwise_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.normal_cone_map_closed
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.embedding_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.section_charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.trivial_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.zero_fibre_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».stack_layer.stack_identity_representable_with_smooth

/-!
# Two embeddings of the normal cone in the same bundle
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A test point that is the point of a map from a scheme is given by a map from its own scheme. -/
theorem exists_hom_of_eq_schemePointObject {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (j : StackInGroupoids.Hom (schemeStack U) W) (v : W.toSchPseudofunctor.CoGrothendieck)
    (h : v = schemePointObject j) :
    ∃ j' : StackInGroupoids.Hom (schemeStack v.base) W,
      (j'.app ⟨op v.base⟩).toFunctor.obj ⟨⟨𝟙 v.base⟩⟩ = v.fiber := by
  subst h
  exact ⟨j, rfl⟩

/-- **Two embeddings of the normal cone in the same bundle.** Let `G` and `G'` be embeddings of the normal cone
of `w` in a bundle and in its pullback along the identity, each induced by a surjection to the conormal
sheaf. The zero fibres and the bundles are equivalent, compatibly with specialization, and the two maps
from the zero fibre of `G'` to the total space of the bundle are given by sections of the bundle which on
small étale charts of `W` are closed immersions and matrices times each other. -/
theorem exists_sections_of_embeddings {K : Type u} [Field K]
    {W M : StackOver (Spec (CommRingCat.of K))}
    (hW : IsSeparatedDMFiniteType W) (hM : IsSeparatedDMFiniteType M) (w : StackOver.Hom W M) {d : ℕ}
    {F X : StackInGroupoids.{u}} {f : StackInGroupoids.Hom F X}
    {N : StackFiniteLocallyFreeModule F} (ν : StackConormalSurjection f N)
    (pW : StackInGroupoids.Hom W.X F) (pM : StackInGroupoids.Hom M.X X)
    (cell : (show W.X.toSchPseudofunctor ⟶ F.toSchPseudofunctor from pW) ≫
        (show F.toSchPseudofunctor ⟶ X.toSchPseudofunctor from f) ≅
      (show W.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from w.left) ≫
        (show M.X.toSchPseudofunctor ⟶ X.toSchPseudofunctor from pM))
    (cartesian : IsTwoCartesian pW w.left f pM)
    (smooth : IsRepresentableWith (HoldsViaSome @Smooth) pM)
    (G : NormalConeEmbeddingInBundle w hW d (stackFiniteLocallyFree_pullback pW N))
    (hG : G.IsInducedBy pM cell ν)
    (ν' : StackConormalSurjection w.left (stackFiniteLocallyFree_pullback pW N))
    (G' : NormalConeEmbeddingInBundle w hW d (stackFiniteLocallyFree_pullback
      (𝟙 W.X.toSchPseudofunctor) (stackFiniteLocallyFree_pullback pW N)))
    (hG' : G'.IsInducedBy (𝟙 M.X.toSchPseudofunctor)
      (λ_ (show W.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from w.left) ≪≫
        (ρ_ (show W.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from w.left)).symm) ν') :
    let E := stackFiniteLocallyFree_pullback pW N
    let C := G.deformation.zero.toStackOver G.deformation.total
    let C' := G'.deformation.zero.toStackOver G'.deformation.total
    ∃ (c : StackOver.Hom C' C) (_ : c.left.IsFiberwiseEquiv) (hcf : IsFlatMorphismDMStacks c.left)
      (hcd : IsPureRelativeDimensionDMStacks c.left 0)
      (_ : ∀ (k : ℤ) (x : rationalChowGroup M.X k),
        rationalChowReindex (Int.add_zero k) (rationalChowFlatPullback G'.coneFinite G.coneFinite c hcf 0
          hcd k (stackDeformationSpecialization G.deformation hM G.deformationFinite G.parameterFlat
            G.openFlat G.openDim k x)) =
        stackDeformationSpecialization G'.deformation hM G'.deformationFinite G'.parameterFlat
          G'.openFlat G'.openDim k x)
      (u : StackOver.Hom (bundleTotalSpace hW.1 G'.bundle) (bundleTotalSpace hW.1 G.bundle))
      (_ : u.left.IsFiberwiseEquiv)
      (_ : IsTwoCartesian u.left (bundleProj hW.1 G'.bundle).left (bundleProj hW.1 G.bundle).left
        (𝟙 W.X.toSchPseudofunctor))
      (χ₀ : @Iso (C'.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory ((c.left.vcomp G.embed.left).vcomp G.bundle.proj)
        G'.deformation.zeroProjection.left)
      (χ₁ : @Iso (C'.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory ((G'.embed.left.vcomp u.left).vcomp G.bundle.proj)
        G'.deformation.zeroProjection.left)
      (σ₀ σ₁ : ((map G'.deformation.zeroProjection.left).op ⋙ E.carrier.val.presheaf ⋙
        CategoryTheory.forget AddCommGrpCat).sections),
      (∀ y : C'.X.toSchPseudofunctor.CoGrothendieck,
        G.bundle.universal.1 (op ((map (c.left.vcomp G.embed.left)).obj y)) =
          (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
            ((coGrothendieckMapIso χ₀).hom.app y).op (σ₀.1 (op y))) ∧
      (∀ y : C'.X.toSchPseudofunctor.CoGrothendieck,
        G.bundle.universal.1 (op ((map (G'.embed.left.vcomp u.left)).obj y)) =
          (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
            ((coGrothendieckMapIso χ₁).hom.app y).op (σ₁.1 (op y))) ∧
      ∀ x : StackPoints W.X, ∃ (U : Scheme.{u}) (j : StackInGroupoids.Hom (schemeStack U) W.X)
        (_ : IsRepresentableWith (HoldsViaSome @Etale) j) (u₀ : U), StackPoints.ofScheme j u₀ = x ∧
        ∃ (y : C'.X.toSchPseudofunctor.CoGrothendieck)
          (m : (map G'.deformation.zeroProjection.left).obj y ⟶ schemePointObject j)
          (_ : Nonempty (IsTerminal (CostructuredArrow.mk m))) (I : Type u) (_ : Fintype I)
          (e : E.pullback (schemePointObject j) ≅ FiniteLocallyFreeSheaf.free (schemePointObject j).base I)
          (φ₀ φ₁ : Over.mk m.base ⟶ (MorphismProperty.Over.forget _ _ (schemePointObject j).base).obj
            ((totalSpaceScheme (schemePointObject j).base).obj (E.pullback (schemePointObject j))))
          (A₀ A₁ : Matrix I I Γ((schemePointObject j).base, ⊤)),
          AlgebraicGeometry.IsClosedImmersion φ₀.left ∧ AlgebraicGeometry.IsClosedImmersion φ₁.left ∧
          σ₀.1 (op y) = bundleChartSection E m φ₀ ∧ σ₁.1 (op y) = bundleChartSection E m φ₁ ∧
          totalSpaceFreeHomEquiv I (Over.mk m.base) (φ₁ ≫ (MorphismProperty.Over.forget _ _ _).map
              ((totalSpaceScheme _).map e.hom)) =
            (A₀.map (Scheme.Hom.appTop m.base)).mulVec (totalSpaceFreeHomEquiv I (Over.mk m.base)
              (φ₀ ≫ (MorphismProperty.Over.forget _ _ _).map ((totalSpaceScheme _).map e.hom))) ∧
          totalSpaceFreeHomEquiv I (Over.mk m.base) (φ₀ ≫ (MorphismProperty.Over.forget _ _ _).map
              ((totalSpaceScheme _).map e.hom)) =
            (A₁.map (Scheme.Hom.appTop m.base)).mulVec (totalSpaceFreeHomEquiv I (Over.mk m.base)
              (φ₁ ≫ (MorphismProperty.Over.forget _ _ _).map ((totalSpaceScheme _).map e.hom))) := by
  intro E C C'
  have hw : IsClosedImmersion w.left := G.deformation.centreClosed
  have hsq' : IsTwoCartesian (𝟙 W.X.toSchPseudofunctor) w.left w.left (𝟙 M.X.toSchPseudofunctor) :=
    isTwoCartesian_of_withCell (HodgeAtoms.isTwoCartesianWithCell_of_isFiberwiseEquiv
      (c := λ_ (show W.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from w.left) ≪≫
        (ρ_ (show W.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from w.left)).symm)
      (StackInGroupoids.Hom.isFiberwiseEquiv_id W.X) (StackInGroupoids.Hom.isFiberwiseEquiv_id M.X))
  obtain ⟨χ, hcomm, hch⟩ := exists_embedding_chart G cell cartesian smooth hw ν hG
  obtain ⟨χ', hcomm', hch'⟩ := exists_embedding_chart G' _ hsq'
    (stackIdentity_isRepresentableWithSmooth M.X) hw ν' hG'
  obtain ⟨c, hce, hcf, hcd, κ, hsp, hcomp⟩ := exists_zeroFibre_comparison hM hw G.deformation
    G'.deformation G.deformationFinite G'.deformationFinite G.parameterFlat G'.parameterFlat G.openFlat
    G.openDim G'.openFlat G'.openDim G.coneFinite G'.coneFinite hcomm hcomm'
  obtain ⟨u, hproj, hue, huc, hsec⟩ := exists_unit_pullback_equiv hW.1 G.bundle G'.bundle
  obtain ⟨χ₀, hχ₀⟩ := universal_eq_of_comp hW.1 G.bundle G.embed.left G.deformation.zeroProjection.left χ
    c.left G'.deformation.zeroProjection.left κ
  obtain ⟨χ₁, hχ₁⟩ := universal_eq_of_unit_pullback hW.1 G.bundle G'.bundle u.left hproj hsec
    G'.embed.left G'.deformation.zeroProjection.left χ'
  obtain ⟨σ₀, h₀, k₀⟩ := exists_section_of_cell hW.1 G.bundle (c.left.vcomp G.embed.left)
    G'.deformation.zeroProjection.left χ₀
  obtain ⟨σ₁, h₁, k₁⟩ := exists_section_of_cell hW.1 G.bundle (G'.embed.left.vcomp u.left)
    G'.deformation.zeroProjection.left χ₁
  refine ⟨c, hce, hcf, hcd, hsp, u, hue, huc, χ₀, χ₁, σ₀, σ₁, h₀, h₁, fun x => ?_⟩
  obtain ⟨B, hB, U, hU, j, hj, hu, u₀, hx, I, hI, he⟩ := exists_trivial_affine_chart hM.1 w hw E x
  refine ⟨U, j, hj, u₀, hx, ?_⟩
  obtain ⟨j', hj'⟩ := exists_hom_of_eq_schemePointObject j B.u hu
  have hU' : IsAffine B.u.base := Eq.mpr (congrArg
    (fun v : W.X.toSchPseudofunctor.CoGrothendieck => IsAffine v.base) hu) hU
  obtain ⟨e⟩ : Nonempty (E.pullback B.u ≅ FiniteLocallyFreeSheaf.free B.u.base I) :=
    Eq.mpr (congrArg (fun v : W.X.toSchPseudofunctor.CoGrothendieck =>
      Nonempty (E.pullback v ≅ FiniteLocallyFreeSheaf.free v.base I)) hu) he
  refine Eq.mp (congrArg (fun v : W.X.toSchPseudofunctor.CoGrothendieck =>
    ∃ (y : C'.X.toSchPseudofunctor.CoGrothendieck)
      (m : (map G'.deformation.zeroProjection.left).obj y ⟶ v)
      (_ : Nonempty (IsTerminal (CostructuredArrow.mk m))) (I : Type u) (_ : Fintype I)
      (e : E.pullback v ≅ FiniteLocallyFreeSheaf.free v.base I)
      (φ₀ φ₁ : Over.mk m.base ⟶ (MorphismProperty.Over.forget _ _ v.base).obj
        ((totalSpaceScheme v.base).obj (E.pullback v)))
      (A₀ A₁ : Matrix I I Γ(v.base, ⊤)),
      AlgebraicGeometry.IsClosedImmersion φ₀.left ∧ AlgebraicGeometry.IsClosedImmersion φ₁.left ∧
      σ₀.1 (op y) = bundleChartSection E m φ₀ ∧ σ₁.1 (op y) = bundleChartSection E m φ₁ ∧
      totalSpaceFreeHomEquiv I (Over.mk m.base) (φ₁ ≫ (MorphismProperty.Over.forget _ _ _).map
          ((totalSpaceScheme _).map e.hom)) =
        (A₀.map (Scheme.Hom.appTop m.base)).mulVec (totalSpaceFreeHomEquiv I (Over.mk m.base)
          (φ₀ ≫ (MorphismProperty.Over.forget _ _ _).map ((totalSpaceScheme _).map e.hom))) ∧
      totalSpaceFreeHomEquiv I (Over.mk m.base) (φ₀ ≫ (MorphismProperty.Over.forget _ _ _).map
          ((totalSpaceScheme _).map e.hom)) =
        (A₁.map (Scheme.Hom.appTop m.base)).mulVec (totalSpaceFreeHomEquiv I (Over.mk m.base)
          (φ₁ ≫ (MorphismProperty.Over.forget _ _ _).map ((totalSpaceScheme _).map e.hom)))) hu) ?_
  have := B.closed
  obtain ⟨q, hq, s, hs, dB, hpar, cB, σ, θ, δ, hδ, r, hr, n, hn, hnb, φ, -, hφ, hval⟩ := hch B hB j' hj'
  obtain ⟨q', hq', s', hs', dB', hpar', cB', σ', θ', δ', hδ', r', hr', n', hn', hnb', φ', hterm', hφ',
    hval'⟩ := hch' B hB j' hj'
  obtain ⟨g, hg, hgn⟩ := hcomp B s s' hs hs' dB dB' hpar hpar' cB cB' σ σ' θ θ' δ hδ δ' hδ' r hr r' hr'
    n hn n' hn'
  let Q : (E.pullback B.u).dual.obj ⟶ B.immersion.conormal.obj := q'
  have hQ : Epi Q := hq'
  let ψ := normalConeToTotalSpace B.immersion (E.pullback B.u) q
  let φ₀ : Over.mk n'.base ⟶ (MorphismProperty.Over.forget _ _ B.u.base).obj
      ((totalSpaceScheme B.u.base).obj (E.pullback B.u)) :=
    Over.homMk ψ.left ((Over.w ψ).trans hnb'.symm)
  let φ₁ : Over.mk n'.base ⟶ (MorphismProperty.Over.forget _ _ B.u.base).obj
      ((totalSpaceScheme B.u.base).obj (E.pullback B.u)) := φ'
  have hφ₁ : φ₁.left = (normalConeToTotalSpace B.immersion (E.pullback B.u) Q).left := hφ'
  obtain ⟨A₀, hA₀⟩ := exists_matrix_of_left_eq B.immersion (E.pullback B.u) e q Q hnb' φ₀ φ₁ rfl hφ₁
  obtain ⟨A₁, hA₁⟩ := exists_matrix_of_left_eq B.immersion (E.pullback B.u) e Q q hnb' φ₁ φ₀ hφ₁ rfl
  refine ⟨schemePointObject cB', n', hterm', I, hI, e, φ₀, φ₁, A₀, A₁, ?_, ?_, ?_, ?_, hA₀, hA₁⟩
  · exact isClosedImmersion_normalConeToTotalSpace_left B.immersion (E.pullback B.u) q
  · exact hφ₁ ▸ isClosedImmersion_normalConeToTotalSpace_left B.immersion (E.pullback B.u) Q
  · refine k₀ (schemePointObject cB') _ (hχ₀ (schemePointObject cB') (schemePointObject cB) g B.u n n' hgn
      φ φ₀ ?_ hval)
    exact hφ.symm.trans ((Category.id_comp _).symm.trans (congrArg (· ≫ φ.left) hg.symm))
  · exact k₁ (schemePointObject cB') _ (hχ₁ (schemePointObject cB') _ (hval'.trans
      ((congrArg _ (bundleChartSection_unit_pullback E n' φ₁)).trans (unit_pullback_map E _ _))))

end HodgeAtoms.Stack
