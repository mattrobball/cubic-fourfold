module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Homogenize

@[expose] public section

namespace HodgeAtoms

/-- The four binary coefficients and their scaling under change of representatives. -/
@[blueprint "cubic_pointed_line_binary_restriction"]
theorem cubicPointedLineBinaryRestriction {A : Type*} [CommRing A]
    (F : MvPolynomial (Fin 6) A) (hF : F.IsHomogeneous 3) :
    let restrict (x y : Fin 6 → A) : Polynomial A :=
      MvPolynomial.eval₂ Polynomial.C
        (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) F
    (∀ x y, restrict x y =
      ∑ j ∈ Finset.range 4, Polynomial.C ((restrict x y).coeff j) * Polynomial.X ^ j) ∧
    ∀ (x y : Fin 6 → A) (a b : A) (j : ℕ), j ≤ 3 →
      (restrict (fun i => a * x i) (fun i => b * y i)).coeff j =
        a ^ (3 - j) * b ^ j * (restrict x y).coeff j := by
  classical
  intro restrict
  let binary (x y : Fin 6 → A) : MvPolynomial (Fin 2) A :=
    F.eval₂ MvPolynomial.C (fun i =>
      MvPolynomial.C (x i) * MvPolynomial.X 1 + MvPolynomial.C (y i) * MvPolynomial.X 0)
  have homogeneous (x y : Fin 6 → A) : (binary x y).IsHomogeneous 3 := by
    exact hF.eval₂ _ _ (MvPolynomial.isHomogeneous_C _)
      (fun _ => (MvPolynomial.isHomogeneous_C_mul_X _ _).add
        (MvPolynomial.isHomogeneous_C_mul_X _ _))
  have homogenize (x y : Fin 6 → A) : (restrict x y).homogenize 3 = binary x y := by
    apply Polynomial.homogenize_eq_of_isHomogeneous (homogeneous x y)
    dsimp only [binary, restrict]
    rw [MvPolynomial.aeval_def]
    change MvPolynomial.eval₂Hom (algebraMap A (Polynomial A)) ![Polynomial.X, 1] _ = _
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
    · ext c
      simp [Polynomial.C_eq_algebraMap]
    · funext i
      simp [Polynomial.C_eq_algebraMap]
  have scale (a b : A) (q : MvPolynomial (Fin 2) A) (d : Fin 2 →₀ ℕ) :
      let rescale : MvPolynomial (Fin 2) A →+* MvPolynomial (Fin 2) A :=
        MvPolynomial.eval₂Hom MvPolynomial.C (fun i =>
          MvPolynomial.C (if i = 0 then b else a) * MvPolynomial.X i)
      (rescale q).coeff d = a ^ d 1 * b ^ d 0 * q.coeff d := by
    intro rescale
    induction q using MvPolynomial.induction_on' with
    | add q r hq hr =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hq, hr, mul_add]
    | monomial m c =>
      have h : rescale (MvPolynomial.monomial m c) =
          MvPolynomial.monomial m (a ^ m 1 * b ^ m 0 * c) := by
        dsimp [rescale]
        rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype, Fin.prod_univ_two,
          MvPolynomial.monomial_eq, Finsupp.prod_fintype, Fin.prod_univ_two] <;> try simp
        simp only [mul_pow, ← map_pow]
        ring
      rw [h]
      simp only [MvPolynomial.coeff_monomial]
      split_ifs with h
      · subst d
        rfl
      · simp
  constructor
  · intro x y
    have hDegree : (restrict x y).natDegree < 4 := by
      dsimp only [restrict]
      rw [MvPolynomial.eval₂_eq]
      apply Nat.lt_succ_of_le
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro d hd
      refine (Polynomial.natDegree_mul_le.trans ?_)
      rw [Polynomial.natDegree_C, zero_add]
      rw [hF.degree_eq_sum_deg_support hd]
      have hlinear (i : Fin 6) :
          (Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · simp
        · exact (Polynomial.natDegree_mul_le).trans (by simpa using (Polynomial.natDegree_X_le (R := A)))
      refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      simpa using Polynomial.natDegree_pow_le_of_le (d i) (hlinear i)
    simpa using (Polynomial.eval₂_eq_sum_range' Polynomial.C hDegree Polynomial.X)
  · intro x y a b j hj
    let d : Fin 2 →₀ ℕ := Finsupp.single 0 j + Finsupp.single 1 (3 - j)
    let rescale : MvPolynomial (Fin 2) A →+* MvPolynomial (Fin 2) A :=
      MvPolynomial.eval₂Hom MvPolynomial.C (fun i =>
        MvPolynomial.C (if i = 0 then b else a) * MvPolynomial.X i)
    have h0 : d 0 = j := by simp [d]
    have h1 : d 1 = 3 - j := by simp [d]
    have coeff_eq (x y : Fin 6 → A) : (binary x y).coeff d = (restrict x y).coeff j := by
      simp [← homogenize, Polynomial.coeff_homogenize, h0, h1, Nat.add_sub_of_le hj]
    have hScale : rescale (binary x y) = binary (fun i => a * x i) (fun i => b * y i) := by
      dsimp only [binary, rescale]
      rw [MvPolynomial.eval₂_comp_left]
      congr 1
      · ext c
        simp
      · funext i
        simp
        ring
    have hs := scale a b (binary x y) d
    change (rescale (binary x y)).coeff d = _ at hs
    rw [hScale, coeff_eq, coeff_eq, h0, h1] at hs
    exact hs

end HodgeAtoms
