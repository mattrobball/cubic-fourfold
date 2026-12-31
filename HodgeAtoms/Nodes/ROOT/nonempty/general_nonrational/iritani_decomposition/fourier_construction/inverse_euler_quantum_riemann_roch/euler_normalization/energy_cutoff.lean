module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped TensorProduct BigOperators

namespace HodgeAtoms.QRR

/-- Energy cutoff for an `eulerJTerm`: if the energy of the embedded class `emb d` is at
least the stage cutoff `n + 1`, the Novikov monomial factor lies in the filtration ideal, so
its image in stage `n` is zero and the whole term vanishes. -/
theorem eulerJTerm_eq_zero_of_energy_ge {Γ Γ' J : Type} [AddCommMonoid Γ] [AddCommMonoid Γ']
    [LinearOrder J] (degΓ' : Γ' →+ ℤ) (ω' : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (emb : Γ →+ Γ') {H : Type} [Ring H] [Algebra ℂ H] {I : Type} [Fintype I]
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (dualClass : I → LaurentPolynomial ℂ ⊗[ℂ] H)
    (novikovWeight : Γ → LaurentPolynomial ℂ) (n : ℕ)
    (t : EulerLoopStage ω' degx pos H n)
    (a : Σ m : ℕ, Γ × (Fin m → ℕ) × I × ℕ)
    (hω : ((n + 1 : ℕ) : ℝ) ≤ ω' (emb a.2.1)) :
    eulerJTerm degΓ' ω' degx pos emb corr φ deg dualClass novikovWeight n t a = 0 := by
  obtain ⟨m, d, k, i, k₀⟩ := a
  have hgen : eulerPolyMonomial Γ' degx 0 (emb d) ∈
      novikovFiltrationGenerators ω' degx pos (n + 1) := by
    rw [novikovFiltrationGenerators_def]
    exact Or.inl ⟨emb d, hω, rfl⟩
  have hmem : eulerPolyMonomial Γ' degx 0 (emb d) ∈ novikovFiltration ω' degx pos n := by
    rw [novikovFiltration_def]
    exact TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span hgen)
  have hmono0 : Ideal.Quotient.mk (novikovFiltration ω' degx pos n)
      (eulerPolyMonomial Γ' degx 0 (emb d)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hins : ∀ (g : EulerStage ω' degx pos n) (D : LaurentPolynomial ℂ ⊗[ℂ] H),
      g = 0 → insertLaurentClass ω' degx pos n k₀ g D = 0 := by
    intro g D hg
    subst hg
    induction D using TensorProduct.inductionOn with
    | tmul u h =>
        rw [insertLaurentClass_tmul]
        simp
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
  simp only [eulerJTerm_def]
  apply hins
  simp only [hmono0, zero_mul, smul_zero, map_zero]

end HodgeAtoms.QRR
