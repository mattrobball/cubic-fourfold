module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_support
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Diagonal
import Mathlib.Algebra.Polynomial.Coeff

public section

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The `z`-polynomial of the `n`-th Laurent coefficient of an element of a graded Laurent
completion over `ℂ` (with `z` of degree `2` and the Laurent variable of negative degree): the
polynomial whose coefficient at degree `a` is the `(a, n)`-coefficient of `x`. This is well
defined because at each Laurent exponent only finitely many `z`-degrees occur. -/
noncomputable def laurentZPoly {degA : ℤ} (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA) (n : ℤ) (x : laur.1) : Polynomial ℂ :=
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  ((laurentCoefficient_support degA hdegA laur x).2 n).toFinset.sum fun a =>
    Polynomial.C (LaurentCompletionPresentation.coefficient laur.2.2.2.2 a n x)
      * Polynomial.X ^ a

/-- The coefficient at degree `a` of `laurentZPoly hdegA laur n x` is the `(a, n)`-coefficient
of `x`. -/
theorem laurentZPoly_coeff {degA : ℤ} (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA) (n : ℤ) (x : laur.1) (a : ℕ) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    (laurentZPoly hdegA laur n x).coeff a =
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 a n x := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  have hmem : ∀ b : ℕ,
      b ∈ ((laurentCoefficient_support degA hdegA laur x).2 n).toFinset ↔
        LaurentCompletionPresentation.coefficient laur.2.2.2.2 b n x ≠ 0 :=
    fun b => Set.Finite.mem_toFinset _
  have hterm : ∀ b : ℕ,
      (Polynomial.C (LaurentCompletionPresentation.coefficient laur.2.2.2.2 b n x) *
        Polynomial.X ^ b).coeff a =
        if a = b then LaurentCompletionPresentation.coefficient laur.2.2.2.2 b n x else 0 := by
    intro b
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hab : a = b <;> simp [hab]
  have hunfold : laurentZPoly hdegA laur n x =
      ((laurentCoefficient_support degA hdegA laur x).2 n).toFinset.sum fun b =>
        Polynomial.C (LaurentCompletionPresentation.coefficient laur.2.2.2.2 b n x) *
          Polynomial.X ^ b := rfl
  rw [hunfold, Polynomial.finsetSum_coeff]
  rw [Finset.sum_congr rfl (fun b _ => hterm b), Finset.sum_ite_eq]
  by_cases ha : a ∈ ((laurentCoefficient_support degA hdegA laur x).2 n).toFinset
  · rw [ite_eq_left ha]
  · rw [ite_eq_right ha]
    exact (not_ne_iff.mp (fun hne => ha ((hmem a).mpr hne))).symm

/-- An element of a graded Laurent completion has vanishing `n`-th Laurent coefficient if and
only if each coefficient of `laurentZPoly hdegA laur n x` vanishes. -/
theorem laurentZPoly_eq_zero_iff {degA : ℤ} (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA) (n : ℤ) (x : laur.1) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    laurentZPoly hdegA laur n x = 0 ↔
      ∀ a : ℕ, LaurentCompletionPresentation.coefficient laur.2.2.2.2 a n x = 0 := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  constructor
  · intro h a
    have hc := laurentZPoly_coeff hdegA laur n x a
    rw [h, Polynomial.coeff_zero a] at hc
    exact hc.symm
  · intro h
    ext a
    have hc := laurentZPoly_coeff hdegA laur n x a
    rw [hc, h a, Polynomial.coeff_zero a]

/-- The `z`-polynomial of the `n`-th Laurent coefficient is additive in the element. -/
theorem laurentZPoly_add {degA : ℤ} (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA) (n : ℤ) (x y : laur.1) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    laurentZPoly hdegA laur n (x + y) =
      laurentZPoly hdegA laur n x + laurentZPoly hdegA laur n y := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  ext a
  rw [Polynomial.coeff_add, laurentZPoly_coeff, laurentZPoly_coeff, laurentZPoly_coeff]
  exact map_add _ _ _

/-- The `z`-polynomial of the `n`-th Laurent coefficient is homogeneous in the element. -/
theorem laurentZPoly_smul {degA : ℤ} (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA) (n : ℤ) (c : ℂ) (x : laur.1) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    laurentZPoly hdegA laur n (c • x) =
      Polynomial.C c * laurentZPoly hdegA laur n x := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  ext a
  rw [Polynomial.coeff_C_mul, laurentZPoly_coeff, laurentZPoly_coeff]
  exact map_smul _ _ _

/-- If every `u⁰`-coefficient of a matrix of elements of a graded Laurent completion is the
identity matrix at `z`-degree `0` and `0` elsewhere, the order-`0` matrix of `z`-polynomials
is the unit matrix. This is the `Fn 0 = 1` step of the `Fn`-matrix packaging for
`identity_limit_uniqueness`. -/
theorem laurentZPoly_order_zero_eq_one {degA : ℤ} (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA)
    (ι : Type) [Fintype ι] [DecidableEq ι] (x : Matrix ι ι laur.1)
    (hx : letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      ∀ (i j : ι) (aa : ℕ),
        LaurentCompletionPresentation.coefficient laur.2.2.2.2 aa 0 (x i j) =
          if i = j ∧ aa = 0 then 1 else 0) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    (fun i j => laurentZPoly hdegA laur (0 : ℤ) (x i j)) =
      (1 : Matrix ι ι (Polynomial ℂ)) := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  ext i j aa
  rw [Matrix.one_apply, laurentZPoly_coeff, hx i j aa]
  by_cases hij : i = j
  · rw [ite_eq_left hij, Polynomial.coeff_one]
    by_cases haa : aa = 0 <;> simp [haa, hij]
  · rw [ite_eq_right hij, Polynomial.coeff_zero]
    simp [hij]

end HodgeAtoms
