module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.labelled_term.api

public noncomputable section
namespace HodgeAtoms
open scoped Classical

/-- Ordered contraction, before the division by the number of orderings of the flags. -/
def bigJFixed_rawContraction {Γ Centre ν : Type} [AddCommMonoid Γ] [AddCommMonoid Centre] [Fintype ν]
    {N : ℕ} (emb : Centre →+ Γ) (δ : Fin N → ℕ)
    (src dual : Fin N → ν → LaurentPolynomial ℂ) (last : ν → LaurentPolynomial ℂ)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ)
    (corr : ∀ s : ℕ, Centre → (Fin s → ν) → (Fin s → ℕ) → LaurentPolynomial ℂ)
    (m₀ : ℕ) (d₀ : Γ) (j : ℕ) (w : Fin m₀ → Fin N) (k : Fin m₀ → ℕ)
    (s : ℕ) (e : Centre) (t : Fin s → ℕ) (σ : Fin m₀ → Fin s) (d : Fin s → Γ) : LaurentPolynomial ℂ :=
  (s.factorial : ℂ) • bigJFixed_labelledTerm emb δ src dual last D corr m₀ d₀ j w k ⟨s,e,t,σ,d⟩

/-- Dividing the ordered contraction by the number of orders gives the labelled term. -/
theorem bigJFixed_rawContraction_factorial {Γ Centre ν : Type} [AddCommMonoid Γ] [AddCommMonoid Centre] [Fintype ν]
    {N : ℕ} (emb : Centre →+ Γ) (δ : Fin N → ℕ)
    (src dual : Fin N → ν → LaurentPolynomial ℂ) (last : ν → LaurentPolynomial ℂ)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ)
    (corr : ∀ s : ℕ, Centre → (Fin s → ν) → (Fin s → ℕ) → LaurentPolynomial ℂ)
    (m₀ : ℕ) (d₀ : Γ) (j : ℕ) (w : Fin m₀ → Fin N) (k : Fin m₀ → ℕ)
    (s : ℕ) (e : Centre) (t : Fin s → ℕ) (σ : Fin m₀ → Fin s) (d : Fin s → Γ) :
    (s.factorial : ℂ)⁻¹ • bigJFixed_rawContraction emb δ src dual last D corr m₀ d₀ j w k s e t σ d =
      bigJFixed_labelledTerm emb δ src dual last D corr m₀ d₀ j w k ⟨s,e,t,σ,d⟩ := by
  exact inv_smul_smul₀ (by exact_mod_cast Nat.factorial_ne_zero s : (s.factorial : ℂ) ≠ 0) _

/-- The ordered contraction uses the Koszul sign and no symmetry factor. -/
theorem bigJFixed_rawContraction_expansion {Γ Centre ν : Type} [AddCommMonoid Γ] [AddCommMonoid Centre] [Fintype ν]
    {N : ℕ} (emb : Centre →+ Γ) (δ : Fin N → ℕ)
    (src dual : Fin N → ν → LaurentPolynomial ℂ) (last : ν → LaurentPolynomial ℂ)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ)
    (corr : ∀ s : ℕ, Centre → (Fin s → ν) → (Fin s → ℕ) → LaurentPolynomial ℂ)
    (m₀ : ℕ) (d₀ : Γ) (j : ℕ) (w : Fin m₀ → Fin N) (k : Fin m₀ → ℕ)
    (s : ℕ) (e : Centre) (t : Fin s → ℕ) (σ : Fin m₀ → Fin s) (d : Fin s → Γ) :
    bigJFixed_rawContraction emb δ src dual last D corr m₀ d₀ j w k s e t σ d =
    (let L := fun i => Finset.univ.filter fun a => σ a = i
    let f := fun i => (L i).orderEmbOfFin rfl
    let inv := ∑ a : Fin m₀, ∑ b : Fin m₀,
      if a < b ∧ σ b < σ a then δ (w a) * δ (w b) else 0
    if (e ≠ 0 ∨ 3 ≤ s + 1) ∧ emb e + ∑ i, d i = d₀ then
      ((-1 : ℂ) ^ inv) •
        ∑ u : Fin (s+1) → ν, (∏ i : Fin s, bigJFixed_leg δ src dual D (L i).card
          (d i) (fun a => k (f i a)) (t i) (fun a => w (f i a)) (u i.castSucc)) *
          last (u (Fin.last s)) * corr (s+1) e u (Fin.snoc (α := fun _ => ℕ) t j)
    else 0) := by
  unfold bigJFixed_rawContraction
  rw [bigJFixed_labelledTerm_expansion]
  dsimp only
  split_ifs
  · rw [← smul_smul, smul_inv_smul₀ (by exact_mod_cast Nat.factorial_ne_zero s : (s.factorial : ℂ) ≠ 0)]
  · exact smul_zero _

end HodgeAtoms
