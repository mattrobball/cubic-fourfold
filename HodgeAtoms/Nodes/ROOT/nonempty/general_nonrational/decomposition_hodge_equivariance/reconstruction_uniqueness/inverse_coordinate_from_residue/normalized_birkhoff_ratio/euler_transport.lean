module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.NoncommRing

public section

namespace HodgeAtoms

/-- Transport a divisor equation and a family of bulk equations through a
ring map with a right-handed chain rule. The factors V need not be central. -/
@[blueprint "HodgeAtoms.eulerEquation_transport"]
theorem eulerEquation_transport {R K : Type*} [Ring R] [Fintype K]
    (s : R →+* R) (D E : R → R) (U : K → R → R) (V : K → R)
    (Z Ψ B T P Q : R)
    (hZ : s Z = Z) (hP : s P = P) (hQ : s Q = Q)
    (hd : D (T * Ψ) = D T * Ψ + T * D Ψ)
    (he : E (s T * s Ψ) = E (s T) * s Ψ + s T * E (s Ψ))
    (chain : ∀ A, E (s A) = s (D A) + ∑ a, s (U a A) * V a)
    (divisor : D Ψ = Z * (Ψ * (P + D B) - (Q + D T) * Ψ))
    (bulk : ∀ a, U a Ψ = Z * (Ψ * U a B - (U a (T * Ψ) - T * U a Ψ))) :
    E (s Ψ) = Z * (s Ψ * (P + E (s B)) - (Q + E (s T)) * s Ψ) := by
  have hsum : (∑ a, s (U a Ψ) * V a) =
      Z * (s Ψ * (∑ a, s (U a B) * V a) -
        ((∑ a, s (U a (T * Ψ)) * V a) - s T * (∑ a, s (U a Ψ) * V a))) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [bulk a]
    rw [map_mul, hZ, map_sub, map_mul, map_sub, map_mul]
    noncomm_ring
  have hdiff : E (s T) * s Ψ = s (D T) * s Ψ +
      ((∑ a, s (U a (T * Ψ)) * V a) - s T * (∑ a, s (U a Ψ) * V a)) := by
    have h := chain (T * Ψ)
    rw [map_mul, he, chain Ψ, hd, map_add, map_mul, map_mul, mul_add] at h
    apply add_right_cancel (b := s T * s (D Ψ) + s T * (∑ a, s (U a Ψ) * V a))
    rw [h]
    noncomm_ring
  rw [chain Ψ, hsum, divisor, map_mul, hZ, map_sub, map_mul, map_mul, map_add,
    map_add, hP, hQ, chain B, add_mul Q (E (s T)), hdiff]
  noncomm_ring

end HodgeAtoms
