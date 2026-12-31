module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.basis_families

public section

namespace HodgeAtoms

open scoped DirectSum

set_option autoImplicit false

/-- If the coefficients of a polynomial are written in a linearly independent family, and the
polynomial is the constant with coordinates `v` under a condition and zero otherwise, then the
coordinates of its coefficients are `v` in degree zero under the condition and zero otherwise. -/
theorem coordinates_of_constant_polynomial {V ι : Type*} [Semiring V] [Module ℂ V] [Fintype ι]
    (φ : ι → V) (hφ : LinearIndependent ℂ φ) (Q : Polynomial V) (a : ℕ → ι → ℂ)
    (ha : ∀ z, Q.coeff z = ∑ i, a z i • φ i) (v : ι → ℂ) (p : Prop) [Decidable p]
    (hQ : Q = if p then Polynomial.C (∑ i, v i • φ i) else 0) (z : ℕ) (i : ι) :
    a z i = if z = 0 ∧ p then v i else 0 := by
  have h : ∑ i, a z i • φ i = ∑ i, (if z = 0 ∧ p then v i else 0) • φ i := by
    rw [← ha, hQ]
    by_cases hp : p
    · rw [ite_eq_left hp, Polynomial.coeff_C]
      by_cases hz : z = 0
      · rw [ite_eq_left hz]
        exact Finset.sum_congr rfl fun i _ => by rw [ite_eq_left ⟨hz, hp⟩]
      · rw [ite_eq_right hz]
        exact (Finset.sum_eq_zero fun i _ => by
          rw [ite_eq_right fun h => hz h.1, zero_smul]).symm
    · rw [ite_eq_right hp, Polynomial.coeff_zero]
      exact (Finset.sum_eq_zero fun i _ => by
        rw [ite_eq_right fun h => hp h.2, zero_smul]).symm
  exact Fintype.linearIndependent_iffₛ.1 hφ _ _ h i

/-- Every element of a direct sum is the sum of its coordinates in the bases of the summands times
the basis elements. -/
theorem directSum_eq_sum_coordinates {M : ℕ → Type*} [∀ q, AddCommGroup (M q)]
    [∀ q, Module ℂ (M q)] {ι : ℕ → Type*} [Fintype (Σ q, ι q)]
    (b : ∀ q, Module.Basis (ι q) ℂ (M q)) (y : ⨁ q, M q) :
    y = ∑ w : Σ q, ι q, (b w.1).repr (y w.1) w.2 • DirectSum.of M w.1 (b w.1 w.2) := by
  classical
  let f : (⨁ q, M q) →ₗ[ℂ] ⨁ q, M q := ∑ w : Σ q, ι q,
    (((b w.1).coord w.2).comp (DirectSum.component ℂ ℕ M w.1)).smulRight
      (DirectSum.of M w.1 (b w.1 w.2))
  have hf : ∀ y, f y = ∑ w : Σ q, ι q, (b w.1).repr (y w.1) w.2 • DirectSum.of M w.1 (b w.1 w.2) :=
    fun y => LinearMap.sum_apply _ _ _
  have h : f = LinearMap.id := by
    refine LinearMap.ext_on (directSum_family_basis b).2 ?_
    rintro _ ⟨v, rfl⟩
    beta_reduce
    rw [hf, Finset.sum_eq_single v]
    · rw [DirectSum.of_eq_same, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
      rfl
    · rintro ⟨q, i⟩ _ hw
      obtain ⟨q', i'⟩ := v
      by_cases hq : q' = q
      · subst hq
        have hi : i' ≠ i := fun h => hw (by rw [h])
        rw [DirectSum.of_eq_same, Module.Basis.repr_self, Finsupp.single_eq_of_ne hi.symm,
          zero_smul]
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hq), map_zero, Finsupp.zero_apply, zero_smul]
    · exact fun h => absurd (Finset.mem_univ v) h
  rw [← hf, h, LinearMap.id_apply]

end HodgeAtoms
