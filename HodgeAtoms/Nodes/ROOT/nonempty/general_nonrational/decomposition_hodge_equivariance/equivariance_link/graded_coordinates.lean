module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Basis.Basic

public section

namespace HodgeAtoms

open scoped DirectSum

/-- In a basis of homogeneous vectors, a homogeneous vector has coordinates only at basis vectors of
its own degree. -/
theorem basis_degree_eq_of_repr_ne_zero {k K : Type*} [CommRing k] {V : ℕ → Type*}
    [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)] (v : Module.Basis K k (⨁ n, V n)) (f : K → ℕ)
    (hv : ∀ i q, q ≠ f i → v i q = 0) (x : ⨁ n, V n) (d : ℕ) (hx : ∀ q, q ≠ d → x q = 0) (i : K)
    (h : v.repr x i ≠ 0) : f i = d := by
  classical
  by_contra hid
  let P : (⨁ n, V n) →ₗ[k] ⨁ n, V n := DirectSum.lof k ℕ V d ∘ₗ DirectSum.component k ℕ V d
  have hP (y : ⨁ n, V n) (hy : ∀ q, q ≠ d → y q = 0) : P y = y := by
    refine DFinsupp.ext fun q => ?_
    by_cases hq : q = d
    · subst hq
      exact DirectSum.of_eq_same q (y q)
    · exact (DirectSum.of_eq_of_ne d q (y d) hq).trans (hy q hq).symm
  have hL : v.coord i ∘ₗ P = 0 := v.ext fun j => by
    by_cases hj : f j = d
    · have : P (v j) = v j := hP _ fun q hq => hv j q (hj ▸ hq)
      have hij : j ≠ i := fun e => hid (e ▸ hj)
      simp [this, Finsupp.single_eq_of_ne, hij.symm]
    · have : P (v j) = 0 := by
        change DirectSum.lof k ℕ V d (v j d) = 0
        rw [hv j d (Ne.symm hj), map_zero]
      simp [this]
  exact h (by simpa [hP x hx] using LinearMap.congr_fun hL x)

end HodgeAtoms
