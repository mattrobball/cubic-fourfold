module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.mixed_cone_specialization_gysin
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_vistoli_cone_equivalence.biprod_projection
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_vistoli_cone_equivalence.biprod_projection.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_square.api
import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_exists.pullback_bundle
import HodgeAtoms.Nodes.def.chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
  {hM : IsSeparatedDMFiniteType M} {hB : SmoothAlgebraicStackOfDimension B b}
  {p : StackOver.Hom M B} {E : RelativePerfectObstructionTheory p.left hM.1 hB.1}
  {r₁ r₀ : ℕ} (H : BehrendFantechiConeWitness hM hB p E r₁ r₀)
  {F : StackOver (Spec (CommRingCat.of k))} {hF : IsSeparatedDMFiniteType F}
  {w : StackOver.Hom F M} {s : ℕ} {N : StackFiniteLocallyFreeModule F.X}
  (G : NormalConeEmbeddingInBundle w hF s N)

@[blueprint "HodgeAtoms.coneSpecialization_towerProjection"]
theorem coneSpecialization_towerProjection :
    let V := bundleTotalSpace hM.1 H.V₁
    let total := stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N
    ∀ (z : StackOver.Hom F V) (L : NormalConeEmbeddingInBundle z hF (r₁ + s) total),
      let pr := mixedConeSpecializationGysin_bundleProjection (H := H) G L.bundle
      IsFlatMorphismDMStacks pr.left ∧ IsPureRelativeDimensionDMStacks pr.left r₁ := by
  intro V total z L
  dsimp only
  rw [coneSpecialization_towerProjection_eq H G L.bundle]
  have hrank : ∀ (y : F.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
      ((stackFiniteLocallyFree_pullback w.left H.M₁).pullback y).rank t = r₁ :=
    fun y t => stackFiniteLocallyFree_pullback_rank w.left H.M₁ r₁ H.V₁.rank_eq y t
  obtain ⟨U, -⟩ := exists_algebraicVectorBundleTotalSpaceZeroSection_sec F.X hF.1 r₁
    (stackFiniteLocallyFree_pullback w.left H.M₁) hrank
  have hv := bundleProjection_flatPureRelativeDimension_overBase F hF r₁ _ U
  exact isFlat_and_pure_of_isTwoCartesian_left
    (sectionProductFirstSquare (V₁ := U) (V₂ := G.bundle) (V₁₂ := L.bundle) hF) hv.1 hv.2

end HodgeAtoms
