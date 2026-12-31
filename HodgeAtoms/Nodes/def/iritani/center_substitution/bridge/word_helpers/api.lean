module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion

public section

open scoped TensorProduct

namespace HodgeAtoms.QRR

/-- The Koszul twist scales the class of a Novikov monomial `Q^d` (with zero `λ`-power and
trivial bulk factor) by `(-1)^(q * degΓ d)`. -/
theorem eulerStageTwist_eulerPolyMonomial_zero {Γ J : Type} [AddCommMonoid Γ]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (degΓ : Γ →+ ℤ) (q : ℤ) (n : ℕ) (d : Γ) :
    eulerStageTwist ω degx pos degΓ q n
        (Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 d)) =
      ((-1 : ℂ) ^ (q * degΓ d)) •
        Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 d) := by
  rw [eulerStageTwist_mk]
  have hx : eulerKoszulTwist degx degΓ q (eulerPolyMonomial Γ degx 0 d) =
      ((-1 : ℂ) ^ (q * degΓ d)) • eulerPolyMonomial Γ degx 0 d := by
    change eulerKoszulTwist degx degΓ q (laurentPolyMonomial Γ degx 0 d) =
      ((-1 : ℂ) ^ (q * degΓ d)) • laurentPolyMonomial Γ degx 0 d
    change Algebra.TensorProduct.map _ _
      (AddMonoidAlgebra.single (0, d) (1 : ℂ) ⊗ₜ[ℂ]
        (1 : BulkSuperPolynomialAlgebra ℂ degx)) = _
    rw [Algebra.TensorProduct.map_tmul, map_one,
      AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
      AddMonoidAlgebra.toMultiplicativeAlgEquiv_single,
      MonoidAlgebra.charTwist_single, AddMonoidAlgebra.toMultiplicativeAlgEquiv_symm_single]
    simp [laurentPolyMonomial]
    show AddMonoidAlgebra.single (0, d) ((-1 : ℂ) ^ (q * degΓ d)) ⊗ₜ[ℂ]
          (1 : BulkSuperPolynomialAlgebra ℂ degx) =
        ((-1 : ℂ) ^ (q * degΓ d)) •
          (AddMonoidAlgebra.single (0, d) (1 : ℂ) ⊗ₜ[ℂ]
            (1 : BulkSuperPolynomialAlgebra ℂ degx))
    simp [TensorProduct.smul_tmul', AddMonoidAlgebra.smul_single]
  calc Ideal.Quotient.mk (novikovFiltration ω degx pos n)
        (eulerKoszulTwist degx degΓ q (eulerPolyMonomial Γ degx 0 d))
      = Ideal.Quotient.mk (novikovFiltration ω degx pos n)
          (((-1 : ℂ) ^ (q * degΓ d)) • eulerPolyMonomial Γ degx 0 d) := by rw [hx]
    _ = ((-1 : ℂ) ^ (q * degΓ d)) •
        Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 d) := by
      rw [← Ideal.Quotient.mkₐ_eq_mk (R₁ := ℂ)]
      exact map_smul _ _ _

end HodgeAtoms.QRR
