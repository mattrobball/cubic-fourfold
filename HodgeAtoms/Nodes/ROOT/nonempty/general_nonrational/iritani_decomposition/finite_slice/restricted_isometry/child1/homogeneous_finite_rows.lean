module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Span.Basic

public noncomputable section
namespace HodgeAtoms
open scoped Classical

local notation "Pos" => {n : ℕ // 0 < n}

/-- Applying a row-finite homogeneous matrix preserves degree and common
linear vanishing conditions, and only finitely many outputs are active. -/
@[blueprint "homogeneous_finite_rows"]
theorem homogeneousFiniteRows {E : Type} [AddCommMonoid E] [Module ℂ E]
    {K J : Type} [Fintype K] (enum : Pos ≃ J) (coords : K → J →₀ ℂ)
    (δ : K → ℕ) (d : Pos → ℕ) (hc : ∀ i a, coords i (enum a) ≠ 0 → d a = δ i)
    (G : ℕ → Submodule ℂ E) (v : K → E) (hv : ∀ i, v i ∈ G (δ i)) :
    let y (a : Pos) := ∑ i : K, coords i (enum a) • v i
    (Function.support y).Finite ∧ (∀ a, y a ∈ G (d a)) ∧
    ∀ {S : Type} [AddCommMonoid S] [Module ℂ S] (L : E →ₗ[ℂ] S),
      (∀ i, L (v i) = 0) → ∀ a, L (y a) = 0 := by
  intro y
  refine ⟨?_, ?_, ?_⟩
  · let U := Finset.univ.biUnion fun i : K => (coords i).support
    refine (U.finite_toSet.preimage enum.injective.injOn).subset ?_
    intro a ha
    by_contra h
    apply ha
    refine Finset.sum_eq_zero fun i hi => ?_
    have hz : coords i (enum a) = 0 := by
      by_contra hne
      exact h (Finset.mem_biUnion.mpr ⟨i, hi, Finsupp.mem_support_iff.mpr hne⟩)
    rw [hz, zero_smul]
  · intro a
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases h : coords i (enum a) = 0
    · rw [h, zero_smul]
      exact Submodule.zero_mem _
    · rw [hc i a h]
      exact Submodule.smul_mem _ _ (hv i)
  · intro S _ _ L hL a
    dsimp only [y]
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hL i, smul_zero]

end HodgeAtoms
