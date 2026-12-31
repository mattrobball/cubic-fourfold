module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Finsupp.Multiset

public noncomputable section

namespace HodgeAtoms

open QRR

/-- The monomial `Q^d x^m` in the stage `n` of the `(Q, x)`-completion over `ℂ[λ, λ⁻¹]`, with
the formal parameters multiplied in increasing order. -/
@[blueprint "euler_stage_monomial"]
def eulerStageMonomial {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (ω : Γ → ℝ) (degx : J → ℤ)
    (pos : J → ℕ) (n : ℕ) (d : Γ) (m : J →₀ ℕ) : EulerStage ω degx pos n :=
  Ideal.Quotient.mk (novikovFiltration ω degx pos n)
    (eulerPolyMonomial Γ degx 0 d *
      ((m.toMultiset.sort (· ≤ ·)).map (eulerPolyVar Γ degx)).prod)

end HodgeAtoms
