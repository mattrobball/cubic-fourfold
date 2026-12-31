module
/-
Copyright (c) 2026 The Hodge Atoms contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti
namespace AlgebraicGeometry
namespace Scheme.Modules

/--
For every scheme `X` and every short exact sequence `S` of `𝒪_X`-modules, the induced
cohomology maps and canonical connecting maps give the long exact sequence in every degree, and
the connecting maps are natural in morphisms of short exact sequences.

This general statement specializes to the stated projective-scheme-over-`ℂ` contract: a
projective `ℂ`-scheme is a scheme, and each coherent `𝒪_X`-module in a short exact sequence is an
object of `X.Modules`. The result requires no projectivity or coherence hypotheses. Exactness
under forgetting the module structures and the natural connecting maps are supplied by the
existing scheme-module cohomology API.
-/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.cohomology_long_exact_sequence"]
theorem cohomology_long_exact_sequence {X : Scheme.{u}} (S : ShortComplex X.Modules)
    (hS : S.ShortExact) :
    Function.Injective (cohomologyMap S.f 0) ∧
      ((∀ n : ℕ,
          Function.Exact (cohomologyMap S.f n) (cohomologyMap S.g n) ∧
            Function.Exact (cohomologyMap S.g n) (cohomologyδ hS n (n + 1) rfl) ∧
            Function.Exact (cohomologyδ hS n (n + 1) rfl) (cohomologyMap S.f (n + 1))) ∧
        (∀ {S₁ S₂ : ShortComplex X.Modules} (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
          (φ : S₁ ⟶ S₂) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
          (x : Cohomology S₁.X₃ n₀),
          cohomologyMap φ.τ₁ n₁ (cohomologyδ h₁ n₀ n₁ h x) =
            cohomologyδ h₂ n₀ n₁ h (cohomologyMap φ.τ₃ n₀ x))) := by
  have hmono : Mono S.f := hS.mono_f
  have hinjective : Function.Injective (cohomologyMap S.f 0) :=
    @cohomologyMap_injective X S.X₁ S.X₂ S.f hmono
  refine ⟨hinjective, ?_⟩
  refine ⟨?_, ?_⟩
  · intro n
    exact ⟨exact_cohomologyMap_cohomologyMap hS n,
      ⟨exact_cohomologyMap_cohomologyδ hS n (n + 1) rfl,
        exact_cohomologyδ_cohomologyMap hS n (n + 1) rfl⟩⟩
  · intro S₁ S₂ h₁ h₂ φ n₀ n₁ h x
    exact cohomologyδ_naturality h₁ h₂ φ n₀ n₁ h x

end Scheme.Modules
end AlgebraicGeometry
end TauCeti
