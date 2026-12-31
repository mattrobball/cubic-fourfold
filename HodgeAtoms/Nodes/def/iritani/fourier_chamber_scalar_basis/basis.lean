module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.LinearAlgebra.Basis.Basic

public section

namespace HodgeAtoms

/-- A polynomial over `H` is a finite combination of the constant basis
polynomials `C (beta i)` with scalar polynomial coefficients, uniquely read
off coefficientwise from `beta.repr`. -/
theorem fourierChamberScalarBasis_exists_coeffPoly {K : ℕ} {H : Type} [Ring H]
    [Algebra ℂ H] (beta : Module.Basis (Fin K) ℂ H) (Rhs : Polynomial H) :
    ∃ p : Fin K → Polynomial ℂ,
      (∀ i k, (p i).coeff k = beta.repr (Rhs.coeff k) i) ∧
      (∑ i, (p i).map (algebraMap ℂ H) * Polynomial.C (beta i) = Rhs) := by
  have hcoeff : ∀ i k,
      ((∑ j ∈ Rhs.support, Polynomial.monomial j (beta.repr (Rhs.coeff j) i)).coeff k) =
        beta.repr (Rhs.coeff k) i := by
    intro i k
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    by_cases hk : k ∈ Rhs.support
    · rw [if_pos hk]
    · rw [if_neg hk]
      have h0 : Rhs.coeff k = 0 := (Polynomial.notMem_support_iff).mp hk
      rw [h0]
      simp
  refine ⟨fun i => ∑ j ∈ Rhs.support,
    Polynomial.monomial j (beta.repr (Rhs.coeff j) i), hcoeff, ?_⟩
  apply Polynomial.ext
  intro k
  rw [Polynomial.finsetSum_coeff]
  have hsmul : ∀ i : Fin K, algebraMap ℂ H (beta.repr (Rhs.coeff k) i) * beta i =
      beta.repr (Rhs.coeff k) i • beta i := by
    intro i
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  simp_rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, hcoeff, hsmul]
  exact Module.Basis.sum_repr beta (Rhs.coeff k)

/-- A homogeneous element of a direct sum has vanishing basis coordinates
outside its degree, for a homogeneous basis. -/
theorem fourierChamberScalarBasis_repr_eq_zero_of_homogeneous
    {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module ℂ (E n)]
    {K : ℕ} {beta : Module.Basis (Fin K) ℂ (DirectSum ℕ E)} {d : Fin K → ℕ}
    (hbeta : ∀ i n, n ≠ d i → (beta i) n = 0)
    {x : DirectSum ℕ E} {N : ℤ} (hx : ∀ n : ℕ, (n : ℤ) ≠ N → x n = 0)
    {i : Fin K} (hi : (d i : ℤ) ≠ N) :
    beta.repr x i = 0 := by
  classical
  set f := beta.repr x with hf
  have hsum_eq : x = ∑ j, f j • beta j := (Module.Basis.sum_repr beta x).symm
  have hcomp : ∀ (y : DirectSum ℕ E) (n : ℕ),
      y n = DirectSum.component ℂ ℕ E n y :=
    fun y n => DirectSum.apply_eq_component ℂ y n
  have hbeta0 : ∀ (j : Fin K) (n : ℕ), (n : ℤ) ≠ (d j : ℤ) → (beta j) n = 0 := by
    intro j n hn
    apply hbeta
    intro hnd
    apply hn
    exact_mod_cast hnd
  have hy0 : (∑ j ∈ Finset.univ.filter (fun j => (d j : ℤ) ≠ N), f j • beta j) = 0 := by
    refine DirectSum.ext_component (R := ℂ) ?_
    intro n
    rw [map_zero, map_sum]
    simp_rw [map_smul, ← hcomp]
    by_cases hn : (n : ℤ) = N
    · apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [hbeta0 j n (by rw [hn]; exact fun h => hj.2 h.symm), smul_zero]
    · have h1 : x n = 0 := hx n hn
      have h2 : x n =
          (∑ j ∈ Finset.univ.filter (fun j => (d j : ℤ) ≠ N), f j • (beta j) n) +
            ∑ j ∈ Finset.univ.filter (fun j => ¬ (d j : ℤ) ≠ N), f j • (beta j) n := by
        rw [hsum_eq, hcomp, map_sum]
        simp_rw [map_smul, ← hcomp]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j => (d j : ℤ) ≠ N) (fun j => f j • (beta j) n)).symm
      have h3 : (∑ j ∈ Finset.univ.filter (fun j => ¬ (d j : ℤ) ≠ N),
          f j • (beta j) n) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_filter] at hj
        have hdj : (d j : ℤ) = N := not_not.mp hj.2
        rw [hbeta0 j n (by rw [hdj]; exact hn), smul_zero]
      rw [h3, add_zero] at h2
      rw [h1] at h2
      exact h2.symm
  have hlin := (Fintype.linearIndependent_iff.mp beta.linearIndependent)
    (fun j => if (d j : ℤ) ≠ N then f j else 0) (by
      have hsumg : (∑ j, (if (d j : ℤ) ≠ N then f j else 0) • beta j) =
          ∑ j ∈ Finset.univ.filter (fun j => (d j : ℤ) ≠ N), f j • beta j := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : (d j : ℤ) ≠ N <;> simp [hj]
      rw [hsumg]
      exact hy0)
  have hi0 := hlin i
  simp [hi] at hi0
  exact hi0

/-- Well-founded recursion of the coefficient equations: a family of scalar
polynomials indexed by pairs with a natural measure, vanishing on the bad
indices and satisfying the basis coefficient equation at every good index,
where the right-hand side at an index may use the family at smaller indices. -/
theorem fourierChamberScalarBasis_exists_rec {α : Type*} {μ : α → ℕ} {K : ℕ}
    {H : Type} [Ring H] [Algebra ℂ H] (beta : Module.Basis (Fin K) ℂ H)
    (bad : α → Prop)
    (Rhs : ∀ x, (∀ y, μ y < μ x → Fin K → Polynomial ℂ) → Polynomial H) :
    ∃ cF : α → Fin K → Polynomial ℂ,
      (∀ x, bad x → cF x = 0) ∧
      ∀ x, ¬ bad x →
        (∑ i, (cF x i).map (algebraMap ℂ H) * Polynomial.C (beta i)) =
          Rhs x (fun y _ => cF y) ∧
        ∀ i k, (cF x i).coeff k =
          beta.repr ((Rhs x (fun y _ => cF y)).coeff k) i := by
  classical
  refine ⟨WellFounded.Nat.fix μ (fun x rec =>
    if bad x then 0
    else Classical.choose (fourierChamberScalarBasis_exists_coeffPoly beta (Rhs x rec))),
    ?_, ?_⟩
  · intro x hbad
    rw [WellFounded.Nat.fix_eq, if_pos hbad]
  · intro x hgood
    rw [WellFounded.Nat.fix_eq, if_neg hgood]
    exact ⟨(Classical.choose_spec
      (fourierChamberScalarBasis_exists_coeffPoly beta (Rhs x _))).2,
      (Classical.choose_spec
      (fourierChamberScalarBasis_exists_coeffPoly beta (Rhs x _))).1⟩

end HodgeAtoms
