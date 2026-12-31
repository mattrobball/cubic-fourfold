module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.UnitaryGroup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.smooth
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ToLin

public section

open MvPolynomial Matrix

namespace HodgeAtoms

variable {m : ℕ}

/-- The value at `x` of the polynomial `F` after the linear change of variables `A` is the value of
`F` at `A x`. -/
theorem eval_linearChange (A : Matrix (Fin m) (Fin m) ℂ) (F : MvPolynomial (Fin m) ℂ)
    (x : Fin m → ℂ) :
    eval x (aeval (fun i => ∑ j, C (A i j) * X j) F) = eval (A *ᵥ x) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp [hp, mulVec, dotProduct]

/-- The gradient of the polynomial `F` after the linear change of variables `A`. -/
theorem eval_pderiv_linearChange (A : Matrix (Fin m) (Fin m) ℂ)
    (F : MvPolynomial (Fin m) ℂ) (x : Fin m → ℂ) (j : Fin m) :
    eval x (pderiv j (aeval (fun i => ∑ j, C (A i j) * X j) F)) =
      ∑ i, eval (A *ᵥ x) (pderiv i F) * A i j := by
  rw [MvPolynomial.pderiv_aeval, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, eval_linearChange]
  congr 1
  simp [pderiv_X, Pi.single_apply]

/-- The rows of a unitary matrix are orthonormal. -/
theorem sum_mul_star_of_unitary {A : Matrix (Fin m) (Fin m) ℂ} (hA : A ∈ unitaryGroup (Fin m) ℂ)
    (i l : Fin m) : ∑ j, A i j * star (A l j) = if i = l then 1 else 0 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff.mp hA) i) l
  rwa [Matrix.mul_apply, Matrix.one_apply] at h

/-- A row vector times a unitary matrix has the same length. -/
theorem sum_mul_star_vecMul_unitary {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A ∈ unitaryGroup (Fin m) ℂ) (g : Fin m → ℂ) :
    ∑ j, (∑ i, g i * A i j) * star (∑ l, g l * A l j) = ∑ i, g i * star (g i) := by
  calc ∑ j, (∑ i, g i * A i j) * star (∑ l, g l * A l j)
      = ∑ j, ∑ i, ∑ l, (g i * star (g l)) * (A i j * star (A l j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        rw [star_mul']
        ring
    _ = ∑ i, ∑ l, (g i * star (g l)) * ∑ j, A i j * star (A l j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ i, g i * star (g i) := by
        simp only [sum_mul_star_of_unitary hA, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]

/-- A unitary change of variables does not change the length of the gradient. -/
theorem sum_norm_pderiv_unitary {A : Matrix (Fin m) (Fin m) ℂ} (hA : A ∈ unitaryGroup (Fin m) ℂ)
    (F : MvPolynomial (Fin m) ℂ) (x : Fin m → ℂ) :
    ∑ j, ‖eval x (pderiv j (aeval (fun i => ∑ j, C (A i j) * X j) F))‖ ^ 2 =
      ∑ i, ‖eval (A *ᵥ x) (pderiv i F)‖ ^ 2 := by
  have hn (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  simp only [hn, eval_pderiv_linearChange]
  exact sum_mul_star_vecMul_unitary hA _

/-- If the gradient of `F` is not zero at `A x` for a unitary matrix `A`, then the gradient of
`F ∘ A` is not zero at `x`. -/
theorem exists_pderiv_ne_linearChange {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A ∈ unitaryGroup (Fin m) ℂ) {F : MvPolynomial (Fin m) ℂ} {x : Fin m → ℂ}
    (hx : ∃ i, eval (A *ᵥ x) (pderiv i F) ≠ 0) :
    ∃ j, eval x (pderiv j (aeval (fun i => ∑ j, C (A i j) * X j) F)) ≠ 0 := by
  by_contra! h
  have h1 := sum_norm_pderiv_unitary hA F x
  simp only [h, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at h1
  obtain ⟨i, hi⟩ := hx
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).mp h1.symm i
    (Finset.mem_univ i)
  exact hi (by simpa using h2)

/-- **The dual vector and unitary changes of variables.** For a unitary matrix `A`, the dual vector
of `F` at `A x` is `A` applied to the dual vector of `F ∘ A` at `x`. -/
@[blueprint "nl_dual_vector_unitary"]
theorem dualVector_unitary {A : Matrix (Fin m) (Fin m) ℂ} (hA : A ∈ unitaryGroup (Fin m) ℂ)
    (F : MvPolynomial (Fin m) ℂ) (x : Fin m → ℂ) :
    dualVector F (A *ᵥ x) =
      A *ᵥ dualVector (aeval (fun i => ∑ j, C (A i j) * X j) F) x := by
  have key (c : ℂ) (g : Fin m → ℂ) (i : Fin m) :
      c * star (g i) = ∑ j, A i j * (c * star (∑ l, g l * A l j)) := by
    calc c * star (g i) = c * ∑ l, star (g l) * ∑ j, A i j * star (A l j) := by
          simp only [sum_mul_star_of_unitary hA, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
      _ = ∑ j, A i j * (c * star (∑ l, g l * A l j)) := by
          simp only [star_sum, star_mul', Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  funext i
  change _ = ∑ j, A i j * dualVector (aeval (fun i => ∑ j, C (A i j) * X j) F) x j
  simp only [dualVector_apply]
  rw [sum_norm_pderiv_unitary hA F x]
  simp only [eval_pderiv_linearChange]
  exact key _ (fun i => eval (A *ᵥ x) (pderiv i F)) i

/-- The derivative of the dual vector field and unitary changes of variables. -/
theorem fderiv_dualVector_unitary {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A ∈ unitaryGroup (Fin m) ℂ) {F : MvPolynomial (Fin m) ℂ} (x : Fin m → ℂ)
    (hx : ∃ i, eval (A *ᵥ x) (pderiv i F) ≠ 0) (v : Fin m → ℂ) :
    fderiv ℝ (dualVector F) (A *ᵥ x) (A *ᵥ v) =
      A *ᵥ fderiv ℝ (dualVector (aeval (fun i => ∑ j, C (A i j) * X j) F)) x v := by
  let L : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
    LinearMap.toContinuousLinearMap (A.mulVecLin.restrictScalars ℝ)
  have hL (w : Fin m → ℂ) : L w = A *ᵥ w := rfl
  have h1 : HasFDerivAt (dualVector F) (fderiv ℝ (dualVector F) (A *ᵥ x)) (L x) :=
    ((contDiffAt_dualVector (m := 1) F _ hx).differentiableAt (by simp)).hasFDerivAt
  have h2 := h1.comp x L.hasFDerivAt
  have h3 := L.hasFDerivAt.comp x ((contDiffAt_dualVector (m := 1) _ x
    (exists_pderiv_ne_linearChange hA hx)).differentiableAt (by simp)).hasFDerivAt
  have h : dualVector F ∘ L = L ∘ dualVector (aeval (fun i => ∑ j, C (A i j) * X j) F) :=
    funext fun y => dualVector_unitary hA F y
  rw [h] at h2
  exact congrArg (fun T : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) => T v) (h2.unique h3)

end HodgeAtoms
