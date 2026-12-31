module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_moments
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.RingTheory.TensorProduct.Basic

public section
open scoped TensorProduct

namespace HodgeAtoms

/-- The normalized cap need only act on an additive group. Extend its
endomorphism ring over the integers before applying the complex recurrence,
then restore the rational weight in the chosen torus coordinate. -/
theorem bigJFixed_chow_moments {R : Type*} [Ring R] {M : Type}
    [AddCommGroup M] [Module ℂ M] (u : Rˣ) (hu : IsNilpotent (1 - (u : R)))
    (w : ℂˣ) (P : R →+ M) :
    let g (k : ℤ) := (↑(w ^ (-k - 1)) : ℂ) • P (↑(u ^ (-k - 1)) : R)
    ∃ (s : Finset ℕ) (c : ℕ → ℂ), ∀ k : ℤ,
      g k = ∑ j ∈ s, c j • g (k - (j + 1 : ℤ)) := by
  intro g
  let i : R →ₐ[ℤ] ℂ ⊗[ℤ] R := Algebra.TensorProduct.includeRight
  let v := Units.map i.toMonoidHom u
  obtain ⟨m, hm⟩ := hu
  have hv : (1 - (1 : ℂ) • (v : ℂ ⊗[ℤ] R)) ^ m = 0 := by
    rw [one_smul]
    change (1 - i u) ^ m = 0
    rw [← map_one i, ← map_sub, ← map_pow, hm, map_zero]
  obtain ⟨s, c, h⟩ := bigJFixed_moving_recurrence v 1 m hv
  let Q := P.toIntLinearMap.liftBaseChange ℂ
  have hQ (l : ℤ) : Q (↑(v ^ l) : ℂ ⊗[ℤ] R) = P (↑(u ^ l) : R) := by
    unfold v
    rw [← map_zpow]
    change Q ((1 : ℂ) ⊗ₜ[ℤ] (↑(u ^ l) : R)) = _
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    rfl
  refine ⟨s, fun j => c j * (↑(w ^ (-(j + 1 : ℤ))) : ℂ), fun k => ?_⟩
  have hk := h Q k
  simp only [hQ] at hk
  unfold g
  rw [hk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, smul_smul, mul_assoc, ← Units.val_mul, ← zpow_add,
    show -(j + 1 : ℤ) + (-(k - (j + 1 : ℤ)) - 1) = -k - 1 by omega, mul_comm]

end HodgeAtoms
