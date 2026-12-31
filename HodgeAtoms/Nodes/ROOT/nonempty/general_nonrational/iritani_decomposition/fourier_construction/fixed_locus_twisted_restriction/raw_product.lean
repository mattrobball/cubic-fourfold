module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.raw_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.leg.api

public noncomputable section
namespace HodgeAtoms
open scoped Classical

/-- Expand a single leg over the possible moving components. A free marking
has one choice and a degree-zero arm without a marking contributes nothing. -/
theorem bigJFixed_leg_sum {Γ ν : Type} [AddCommMonoid Γ] {N : ℕ}
    (δ : Fin N → ℕ) (src dual : Fin N → ν → LaurentPolynomial ℂ)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ)
    (m : ℕ) (d : Γ) (k : Fin m → ℕ) (t : ℕ) (w : Fin m → Fin N)
    {A : Type} [Fintype A] (H : A → Fin N → LaurentPolynomial ℂ)
    (hf : m = 1 ∧ d = 0 → Fintype.card A = 1)
    (hs : d ≠ 0 ∨ 3 ≤ m + 1 → ∀ l, D m d (Fin.snoc (α := fun _ => Fin N) w l) k t =
      ∑ a, H a l) (r : ν) :
    bigJFixed_leg δ src dual D m d k t w r =
    ∑ a : A, if h : m = 1 ∧ d = 0 then
      let b : Fin m := ⟨0,by rw [h.1]; decide⟩
      if t = k b then src (w b) r else 0
    else if m = 0 ∧ d = 0 then 0
    else (-1 : LaurentPolynomial ℂ) ^ (t + 1) *
      ∑ l, (-1 : LaurentPolynomial ℂ) ^ (δ l) * H a l * dual l r := by
  rw [bigJFixed_leg_def]
  by_cases h : m = 1 ∧ d = 0
  · simp only [dite_eq_left h, Finset.sum_const, Finset.card_univ, hf h, one_smul]
  simp only [dite_eq_right h]
  by_cases z : m = 0 ∧ d = 0
  · simp only [ite_eq_left z, Finset.sum_const_zero]
  have hd : d ≠ 0 ∨ 3 ≤ m + 1 := by
    by_cases hd : d = 0
    · right
      simp only [hd, and_true] at h z
      omega
    · exact Or.inl hd
  simp only [ite_eq_right z, hs hd, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Expand an ordered contraction over independent choices of a central class
and a moving component for each flag, keeping the order of the insertions. -/
theorem bigJFixed_rawContraction_product {Γ Centre ν : Type} [AddCommMonoid Γ] [AddCommMonoid Centre] [Fintype ν]
    {N : ℕ} (emb : Centre →+ Γ) (δ : Fin N → ℕ)
    (src dual : Fin N → ν → LaurentPolynomial ℂ) (last : ν → LaurentPolynomial ℂ)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ)
    (corr : ∀ s : ℕ, Centre → (Fin s → ν) → (Fin s → ℕ) → LaurentPolynomial ℂ)
    (m₀ : ℕ) (d₀ : Γ) (j : ℕ) (w : Fin m₀ → Fin N) (k : Fin m₀ → ℕ)
    (s : ℕ) (e : Centre) (t : Fin s → ℕ) (σ : Fin m₀ → Fin s) (d : Fin s → Γ)
    {B : Type} [Fintype B] {A : Fin s → Type} [∀ i, Fintype (A i)]
    (P : ∀ i, A i → ν → LaurentPolynomial ℂ) (Z : B → (Fin (s+1) → ν) → LaurentPolynomial ℂ)
    (hP : ∀ i r,
      let L := Finset.univ.filter fun a => σ a = i
      let f := L.orderEmbOfFin rfl
      bigJFixed_leg δ src dual D L.card (d i) (fun a => k (f a)) (t i)
        (fun a => w (f a)) r = ∑ a, P i a r)
    (hZ : ∀ u, corr (s+1) e u (Fin.snoc (α := fun _ => ℕ) t j) = ∑ b, Z b u) :
    bigJFixed_rawContraction emb δ src dual last D corr m₀ d₀ j w k s e t σ d =
    (let inv := ∑ a : Fin m₀, ∑ b : Fin m₀,
      if a < b ∧ σ b < σ a then δ (w a) * δ (w b) else 0
    if (e ≠ 0 ∨ 3 ≤ s + 1) ∧ emb e + ∑ i, d i = d₀ then
      ∑ b : B, ∑ a : ∀ i, A i, ((-1 : ℂ) ^ inv) •
        ∑ u : Fin (s+1) → ν, (∏ i : Fin s, P i (a i) (u i.castSucc)) *
          last (u (Fin.last s)) * Z b u
    else 0) := by
  rw [bigJFixed_rawContraction_expansion]
  dsimp only at hP ⊢
  split_ifs
  · simp only [hP, hZ, Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
  · rfl

end HodgeAtoms
