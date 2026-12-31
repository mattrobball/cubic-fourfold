module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.induced_embedding
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_vistoli_cone_equivalence.biprod_bundle
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pullback_id
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.zero_section_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_immersion_composition_on_stacks

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- A conormal surjection for the composite with the bundle zero section gives
an induced embedding in the sum bundle, with its original Cartesian presentation. -/
theorem coneSpecialization_zeroEmbedding
    {k : Type} [Field k] {M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    {hM : IsSeparatedDMFiniteType M} {hB : SmoothAlgebraicStackOfDimension B b}
    {p : StackOver.Hom M B} {E : RelativePerfectObstructionTheory p.left hM.1 hB.1}
    {r₁ r₀ : ℕ} (H : BehrendFantechiConeWitness hM hB p E r₁ r₀)
    {W : StackOver (Spec (CommRingCat.of k))} {hW : IsSeparatedDMFiniteType W}
    {w : StackOver.Hom W M} {c : ℕ} {N : StackFiniteLocallyFreeModule W.X}
    (G : NormalConeEmbeddingInBundle w hW c N) :
    let V := bundleTotalSpace hM.1 H.V₁
    let total := stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N
    ∀ (z : StackOver.Hom W V), z.left = w.left.vcomp H.V₁.zero →
      ∀ lam : StackConormalSurjection z.left total,
      ∃ (L : NormalConeEmbeddingInBundle z hW (r₁ + c) total)
        (L' : NormalConeEmbeddingInBundle z hW (r₁ + c)
          (stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) total)),
        HEq L L' ∧ L'.IsInducedBy (𝟙 V.X.toSchPseudofunctor)
          (λ_ (show W.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from z.left) ≪≫
            (ρ_ (show W.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from z.left)).symm) lam := by
  intro V total z hz lam
  have hV := bundleTotalSpace_isSeparatedDMFiniteType_overBase M hM r₁ H.M₁ H.V₁
  have hclosed : Stack.IsClosedImmersion z.left := by
    rw [hz]
    exact closedImmersionCompositionOnStacks w.left H.V₁.zero G.deformation.centreClosed
      (vectorBundleZeroSection_isClosedImmersion M hM.1 r₁ H.M₁ H.V₁)
  obtain ⟨L', hL'⟩ := coneSpecialization_inducedEmbedding hW hV z hclosed (r₁ + c) total
    (mixedConeSpecializationGysin_biprodModule_rank H G) lam
  have e := congrArg (NormalConeEmbeddingInBundle z hW (r₁ + c))
    (stackFiniteLocallyFree_pullback_id_eq total)
  exact ⟨cast e L', L', cast_heq e L', hL'⟩

end HodgeAtoms
