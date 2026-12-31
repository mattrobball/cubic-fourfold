module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.mixed_cone_specialization_gysin.api
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle
public import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
public import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_virtual_fundamental_class

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
  {hM : IsSeparatedDMFiniteType M} {hB : SmoothAlgebraicStackOfDimension B b}
  {p : StackOver.Hom M B} {E : RelativePerfectObstructionTheory p.left hM.1 hB.1}
  {r₁ r₀ : ℕ} {F : StackOver (Spec (CommRingCat.of k))} {hF : IsSeparatedDMFiniteType F}
  {w : StackOver.Hom F M} {s : ℕ} {N : StackFiniteLocallyFreeModule F.X}

/-- The biproduct of the pulled-back obstruction bundle and the normal module has constant
rank `r₁ + s` on every scheme slice of `F`. -/
theorem mixedConeSpecializationGysin_biprodModule_rank
    (H : BehrendFantechiConeWitness hM hB p E r₁ r₀)
    (G : NormalConeEmbeddingInBundle w hF s N)
    (x : F.X.toSchPseudofunctor.CoGrothendieck) (t : x.base) :
    ((stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N).pullback x).rank t =
      r₁ + s := by
  classical
  have hrankW : ∀ (y : M.X.toSchPseudofunctor.CoGrothendieck) (t' : y.base),
      (H.M₁.pullback y).rank t' = r₁ :=
    fun y t' => H.V₁.rank_eq y t'
  have hrank : ∀ (y : F.X.toSchPseudofunctor.CoGrothendieck) (t' : y.base),
      ((stackFiniteLocallyFree_pullback w.left H.M₁).pullback y).rank t' = r₁ :=
    fun y t' => stackFiniteLocallyFree_pullback_rank w.left H.M₁ r₁ hrankW y t'
  have hrankN : ∀ (y : F.X.toSchPseudofunctor.CoGrothendieck) (t' : y.base),
      (N.pullback y).rank t' = s :=
    fun y t' => G.bundle.rank_eq y t'
  exact stackFiniteLocallyFree_biprod_rank _ _ r₁ s hrank hrankN x t

/-- The biproduct bundle for the mixed cone comparison carries a rank-`r₁ + s` total-space
package over `F` whose total space is separated Deligne–Mumford of finite type and whose
projection is flat of pure relative dimension `r₁ + s`. These are exactly the bundle-side
fields (`bundle`, `bundleFinite`, `bundleFlat`, `bundleDim`) of the expected
`NormalConeEmbeddingInBundle z hF (r₁ + s)
(stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N)`. -/
theorem mixedConeSpecializationGysin_biprodBundle
    (H : BehrendFantechiConeWitness hM hB p E r₁ r₀)
    (G : NormalConeEmbeddingInBundle w hF s N) :
    let total := stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N
    ∃ bundle : AlgebraicVectorBundleTotalSpaceZeroSection F.X hF.1 (r₁ + s) total,
      IsSeparatedDMFiniteType (bundleTotalSpace hF.1 bundle) ∧
      IsFlatMorphismDMStacks (bundleProj hF.1 bundle).left ∧
      IsPureRelativeDimensionDMStacks (bundleProj hF.1 bundle).left (r₁ + s) := by
  classical
  let total := stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N
  have hrank : ∀ x : F.X.toSchPseudofunctor.CoGrothendieck, ∀ t : x.base,
      (total.pullback x).rank t = r₁ + s :=
    fun x t => mixedConeSpecializationGysin_biprodModule_rank H G x t
  obtain ⟨bundle, -⟩ :=
    exists_algebraicVectorBundleTotalSpaceZeroSection_sec F.X hF.1 (r₁ + s) total hrank
  have hfinite : IsSeparatedDMFiniteType (bundleTotalSpace hF.1 bundle) :=
    bundleTotalSpace_isSeparatedDMFiniteType_overBase F hF (r₁ + s) total bundle
  have hflatdim := bundleProjection_flatPureRelativeDimension_overBase F hF (r₁ + s) total bundle
  exact ⟨bundle, hfinite, hflatdim.1, hflatdim.2⟩

end HodgeAtoms
