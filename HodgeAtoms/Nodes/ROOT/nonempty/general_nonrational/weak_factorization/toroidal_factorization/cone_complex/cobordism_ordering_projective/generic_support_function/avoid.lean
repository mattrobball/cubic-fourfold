module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Avoiding finitely many hyperplanes over the integers

A finite family of nonzero real coefficient vectors on a finite index type has a common
non-root: evaluating the coefficient polynomials at one large integer avoids every
hyperplane at once. This is the genericity step for perturbing circuit slopes: the values
of the perturbation on the global rays are the powers of one integer exponentiated along an
enumeration of the rays, so each slope difference is a nonzero polynomial in that integer.
-/

public section

namespace HodgeAtoms

/-- Integer values on a finite index type avoiding finitely many nonzero real linear
functionals: for coefficient vectors `c j` (each somewhere nonzero) there are integers
`F i` with `∑ i, (F i : ℝ) * c j i ≠ 0` for every `j`. -/
theorem exists_int_avoid {ι J : Type*} [Fintype ι] [Fintype J] (c : J → ι → ℝ)
    (hc : ∀ j, ∃ i, c j i ≠ 0) :
    ∃ F : ι → ℤ, ∀ j, ∑ i, (F i : ℝ) * c j i ≠ 0 := by
  classical
  -- Enumerate the index type by distinct natural exponents.
  let e : ι → ℕ := fun i => (Fintype.equivFin ι i).val
  have he : Function.Injective e :=
    Fin.val_injective.comp (Fintype.equivFin ι).injective
  -- The coefficient polynomials, one per functional.
  let p : J → Polynomial ℝ := fun j => ∑ i, Polynomial.C (c j i) * Polynomial.X ^ (e i)
  have hcoeff : ∀ j i₀, (p j).coeff (e i₀) = c j i₀ := by
    intro j i₀
    show (∑ i, Polynomial.C (c j i) * Polynomial.X ^ (e i)).coeff (e i₀) = c j i₀
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀]
    · simp [Polynomial.coeff_C_mul_X_pow]
    · intro i _ hne
      simp [Polynomial.coeff_C_mul_X_pow, show e i₀ ≠ e i from fun h => hne (he h).symm]
    · simp
  have hp : ∀ j, p j ≠ 0 := by
    intro j hj
    obtain ⟨i₀, hi₀⟩ := hc j
    have h0 := hcoeff j i₀
    rw [hj] at h0
    simp at h0
    exact hi₀ h0.symm
  have heval : ∀ j (t : ℝ), (p j).eval t = ∑ i, (t ^ (e i)) * c j i := by
    intro j t
    have h := map_sum (Polynomial.evalRingHom t)
      (fun i => Polynomial.C (c j i) * Polynomial.X ^ (e i)) Finset.univ
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at h
    show (∑ i, Polynomial.C (c j i) * Polynomial.X ^ (e i)).eval t = _
    rw [h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- One integer beyond every root of every polynomial.
  let S : Finset ℝ := Finset.univ.biUnion fun j => (p j).roots.toFinset
  have hSbdd : BddAbove (S : Set ℝ) := S.finite_toSet.bddAbove
  obtain ⟨b, hb⟩ := hSbdd
  obtain ⟨t, ht⟩ := exists_int_gt b
  have htS : (t : ℝ) ∉ S := fun hmem => by
    have h1 : (t : ℝ) ≤ b := hb hmem
    linarith
  refine ⟨fun i => t ^ (e i), fun j => ?_⟩
  have hroot : (t : ℝ) ∉ (p j).roots := by
    intro hmem
    apply htS
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨j, Multiset.mem_toFinset.mpr hmem⟩
  have hev : (p j).eval (t : ℝ) ≠ 0 := by
    intro h0
    exact hroot ((Polynomial.mem_roots (hp j)).mpr h0)
  rw [heval j] at hev
  refine fun h0 => hev ?_
  rw [← h0]
  exact Finset.sum_congr rfl fun i _ => by simp only [Int.cast_pow]
