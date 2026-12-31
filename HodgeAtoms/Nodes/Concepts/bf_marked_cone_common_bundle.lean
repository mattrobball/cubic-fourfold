module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.section_extension
import HodgeAtoms.Nodes.Concepts.closed_substack_eq_of_pointwise
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_chart
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false in
local notation "Cell(" A ", " B "; " f ", " g ")" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor A) (G := StackInGroupoids.toSchPseudofunctor B)) f g

/-- The two presentations of the same full obstruction morphism have a common bundle chart.
It carries the same closed inverse-image cone for both quotient maps. -/
@[blueprint "bf_marked_cone_common_bundle"]
theorem bfMarkedConeCommonBundle {k : Type} [Field k]
    {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E F : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    {r₁ r₀ s₁ s₀ : ℕ} (G : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (H : BehrendFantechiConeWitness hX hB p F s₁ s₀)
    (j : DerivedCategory.Q.obj E.resolution ≅ DerivedCategory.Q.obj F.resolution)
    (square : j.hom ≫ F.morphism = E.morphism ≫
      (dmCotangentIdentitySquareIso hX.1 hB.1 p.left E.presentation F.presentation).hom) :
    ∃ (N : StackFiniteLocallyFreeModule X.X)
      (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 (r₁ + s₀) N),
      let U : StackOver (Spec (CommRingCat.of k)) := ⟨V.total, V.proj.vcomp X.toBase⟩
      ∃ (g : StackOver.Hom U G.presentation.bundle) (h : StackOver.Hom U H.presentation.bundle),
        IsSeparatedDMFiniteType U ∧
        IsFlatMorphismDMStacks V.proj ∧ IsPureRelativeDimensionDMStacks V.proj (r₁ + s₀) ∧
        IsFlatMorphismDMStacks g.left ∧ IsPureRelativeDimensionDMStacks g.left s₀ ∧
        IsFlatMorphismDMStacks h.left ∧ IsPureRelativeDimensionDMStacks h.left r₀ ∧
        Nonempty Cell(U.X, X.X; g.left.vcomp G.presentation.projection.left, V.proj) ∧
        Nonempty Cell(U.X, X.X; h.left.vcomp H.presentation.projection.left, V.proj) ∧
        (G.presentation.cone.subcone.inverseImage G.presentation.quotient.left).inverseImage g.left =
          (H.presentation.cone.subcone.inverseImage H.presentation.quotient.left).inverseImage h.left := by
  obtain ⟨N, π, ρ, hn, hn', hπ, hρ, test⟩ :=
    exists_markedConeSectionExtension hX hB p E F G H j square
  obtain ⟨V, -⟩ := exists_algebraicVectorBundleTotalSpaceZeroSection_sec X.X hX.1 (r₁ + s₀) N hn
  obtain ⟨g₀, g, hg, pg, sg, fg, dg, cg⟩ := bfCommonFlatChartOf hX hB p G V π s₀ hn
  obtain ⟨h₀, h, hh, ph, sh, fh, dh, ch⟩ := bfCommonFlatChartOf hX hB p H V ρ r₀ hn'
  obtain ⟨fv, dv⟩ := bundleProjection_flatPureRelativeDimension_overBase X hX (r₁ + s₀) N V
  refine ⟨N, V, g, h,
    bundleTotalSpace_isSeparatedDMFiniteType_overBase X hX (r₁ + s₀) N V,
    fv, dv, fg, dg, fh, dh, cg, ch, ?_⟩
  apply closedSubstack_eq_of_pointwise
  intro T z
  let y : V.total.toSchPseudofunctor.CoGrothendieck := ⟨Opposite.unop T.as, z⟩
  exact test _ g₀ h₀ g h hg hh y _ (V.universal.1 (Opposite.op y)) (sg y) (sh y)

end HodgeAtoms.Stack
