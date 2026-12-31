module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.TensorProduct.Free
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration
public import Mathlib.Algebra.MonoidAlgebra.Grading

public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (degΓ : Γ →+ ℤ)
  (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)

theorem koszulTwist_mem_filtration (q : ℤ) (n : ℕ) (x : Poly Γ degx)
    (hx : x ∈ filtration ω degx pos n) :
    (polyGrading degΓ degx).koszulTwist q x ∈ filtration ω degx pos n := by
  classical
  let gr := polyGradedAlgebra degx degΓ
  rw [← DirectSum.sum_support_decompose (polyGrading degΓ degx).piece x, map_sum]
  refine Submodule.sum_mem _ fun w _ => ?_
  rw [(polyGrading degΓ degx).koszulTwist_apply_of_mem (SetLike.coe_mem _)]
  exact Submodule.smul_of_tower_mem _ _ (filtration_isHomogeneous ω degx pos degΓ n w hx)

/-- The sign operator of a stage: an element of degree `w` is multiplied by `(-1)^(q w)`. -/
def stageTwist (q : ℤ) (n : ℕ) : Stage ω degx pos n →ₗ[ℂ] Stage ω degx pos n :=
  Submodule.mapQ ((filtration ω degx pos n).restrictScalars ℂ)
    ((filtration ω degx pos n).restrictScalars ℂ) ((polyGrading degΓ degx).koszulTwist q)
    (fun x hx => koszulTwist_mem_filtration degΓ ω degx pos q n x hx)

variable {H : Type} [AddCommGroup H] [Module ℂ H] {I : Type} [Fintype I]

/-- The extension of correlators `corr` with values in `ℂ[λ⁻¹]` to insertions `t_j ψ^{k_j}` with
`t_j` in `(P / I_(n+1)) ⊗ H`, for a homogeneous basis `φ` of `H`: the coefficients are collected on
the left, with the Koszul sign of moving the coefficient of each insertion past the classes of the
earlier insertions. -/
def stageCorrelator
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → Polynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (n : ℕ) {m : ℕ} (d : Γ)
    (t : Fin m → Stage ω degx pos n ⊗[ℂ] H) (k : Fin m → ℕ) : Stage ω degx pos n :=
  ∑ i : Fin m → I,
    (List.ofFn fun j : Fin m =>
      stageTwist degΓ ω degx pos (∑ l : Fin m, if l < j then (deg (i l) : ℤ) else 0) n
        ((φ.baseChange (Stage ω degx pos n)).repr (t j) (i j))).prod *
      Polynomial.aeval (Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx 1 0))
        (corr m d (fun j => φ (i j)) k)

end HodgeAtoms.QRR
