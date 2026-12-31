module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Flat pullback along a vector bundle is bijective on rational Chow groups. -/
@[blueprint "chow_vector_bundle_homotopy"]
theorem rationalChowVectorBundleHomotopy
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
    let π : StackOver.Hom V X := Over.homMk bundle.proj rfl
    ∀ (hV : IsDeligneMumford V.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V)
      (hf : IsFlatMorphismDMStacks π.left) (hr : IsPureRelativeDimensionDMStacks π.left r)
      (d : ℤ),
        Function.Bijective (rationalChowFlatPullback hV hX π hf r hr d) := by
  intro V π hV hf hr d
  have hF : Function.Bijective (FlatPullback K hV hX π hf r hr d) :=
    ⟨vectorBundleFlatPullbackInjective X hX r E bundle hV hf hr d,
      vectorBundleFlatPullbackSurjective X hX r E bundle hV hf hr d⟩
  show Function.Bijective ⇑((rationalChowQuotientComparison V hV
      (d + (r : ℤ))).exists.choose.toLinearMap ∘ₗ FlatPullback K hV hX π hf r hr d ∘ₗ
    (rationalChowQuotientComparison X hX d).exists.choose.symm.toLinearMap)
  have h1 : Function.Bijective ⇑((rationalChowQuotientComparison V hV
      (d + (r : ℤ))).exists.choose.toLinearMap) := LinearEquiv.bijective _
  have h2 : Function.Bijective ⇑((rationalChowQuotientComparison X hX d).exists.choose.symm.toLinearMap) :=
    LinearEquiv.bijective _
  show Function.Bijective (⇑((rationalChowQuotientComparison V hV
      (d + (r : ℤ))).exists.choose.toLinearMap) ∘
    (⇑(FlatPullback K hV hX π hf r hr d) ∘ ⇑((rationalChowQuotientComparison X hX d).exists.choose.symm.toLinearMap)))
  exact Function.Bijective.comp h1 (Function.Bijective.comp hF h2)

end HodgeAtoms.Stack
