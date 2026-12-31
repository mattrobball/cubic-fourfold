module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.LinearCombination

/-! # The sequence of maximal minors of a matrix with one more row than columns -/

public section

open Matrix

namespace HodgeAtoms.SchemeGRR

variable {R : Type*} [CommRing R] {r : ℕ}

/-- The signed maximal minor of a matrix with one more row than columns, leaving out the row `i`. -/
def signedMinor (A : Matrix (Fin (r + 1)) (Fin r) R) (i : Fin (r + 1)) : R :=
  (-1) ^ (i : ℕ) * (A.submatrix i.succAbove id).det

/-- The matrix `A` with the vector `v` put in front as a new column. -/
private def bordered (A : Matrix (Fin (r + 1)) (Fin r) R) (v : Fin (r + 1) → R) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  Matrix.of fun i => Fin.cons (v i) (A i)

omit [CommRing R] in
private theorem bordered_zero (A : Matrix (Fin (r + 1)) (Fin r) R) (v : Fin (r + 1) → R)
    (i : Fin (r + 1)) : bordered A v i 0 = v i := rfl

private theorem det_bordered (A : Matrix (Fin (r + 1)) (Fin r) R) (v : Fin (r + 1) → R) :
    (bordered A v).det = signedMinor A ⬝ᵥ v := by
  rw [det_succ_column_zero, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bordered_zero, signedMinor]
  have e : (bordered A v).submatrix i.succAbove Fin.succ = A.submatrix i.succAbove id := by
    ext a b
    rfl
  rw [e]
  ring

private theorem adjugate_bordered (A : Matrix (Fin (r + 1)) (Fin r) R) (v : Fin (r + 1) → R)
    (i : Fin (r + 1)) : (bordered A v).adjugate 0 i = signedMinor A i := by
  rw [adjugate_fin_succ_eq_det_submatrix, signedMinor]
  have e : (bordered A v).submatrix i.succAbove (Fin.succAbove 0) = A.submatrix i.succAbove id := by
    ext a b
    rfl
  rw [e]
  simp

/-- The signed minors vanish on the columns. -/
theorem signedMinor_mulVec (A : Matrix (Fin (r + 1)) (Fin r) R) (x : Fin r → R) :
    signedMinor A ⬝ᵥ (A *ᵥ x) = 0 := by
  have key (j : Fin r) : signedMinor A ⬝ᵥ (fun i => A i j) = 0 := by
    rw [← det_bordered]
    exact det_zero_of_column_eq (i := 0) (j := j.succ) (Fin.succ_ne_zero j).symm fun i => rfl
  rw [dotProduct_mulVec]
  have e : signedMinor A ᵥ* A = 0 := funext key
  rw [e, zero_dotProduct]

/-- A signed minor kills the kernel of the matrix. -/
private theorem signedMinor_smul_eq_zero (A : Matrix (Fin (r + 1)) (Fin r) R) (x : Fin r → R)
    (hx : A *ᵥ x = 0) (i : Fin (r + 1)) : signedMinor A i • x = 0 := by
  let M := A.submatrix i.succAbove id
  have hM : M *ᵥ x = 0 := funext fun k => congrFun hx (i.succAbove k)
  have h : M.det • x = 0 := by
    have := congrArg (M.adjugate *ᵥ ·) hM
    simpa [mulVec_mulVec, adjugate_mul, smul_mulVec] using this
  rw [signedMinor, mul_smul]
  exact (congrArg _ h).trans (smul_zero _)

/-- A signed minor moves the kernel of the minors into the image of the matrix. -/
private theorem signedMinor_smul_mem (A : Matrix (Fin (r + 1)) (Fin r) R) (v : Fin (r + 1) → R)
    (hv : signedMinor A ⬝ᵥ v = 0) (i : Fin (r + 1)) : ∃ w, A *ᵥ w = signedMinor A i • v := by
  let B := bordered A v
  refine ⟨fun j => -B.adjugate j.succ i, funext fun k => ?_⟩
  have h : (B * B.adjugate) k i = 0 := by
    rw [mul_adjugate, det_bordered, hv, zero_smul]
    rfl
  rw [Matrix.mul_apply, Fin.sum_univ_succ, adjugate_bordered] at h
  have h' : v k * signedMinor A i + ∑ j : Fin r, A k j * B.adjugate j.succ i = 0 := h
  rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  simp only [mul_neg, Finset.sum_neg_distrib]
  linear_combination -h'

private theorem combine_eq_zero (c : Fin (r + 1) → R) (x : Fin r → R)
    (h : ∀ i, c i • x = 0) {a : R} (ha : a ∈ Ideal.span (Set.range c)) : a • x = 0 := by
  induction ha using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h i
  | zero => exact zero_smul _ _
  | add y z _ _ hy hz => rw [add_smul, hy, hz, add_zero]
  | smul t y _ hy => rw [smul_eq_mul, mul_smul, hy, smul_zero]

private theorem combine_mem (A : Matrix (Fin (r + 1)) (Fin r) R) (v : Fin (r + 1) → R)
    (h : ∀ i, ∃ w, A *ᵥ w = signedMinor A i • v) {a : R}
    (ha : a ∈ Ideal.span (Set.range (signedMinor A))) : ∃ w, A *ᵥ w = a • v := by
  induction ha using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h i
  | zero => exact ⟨0, by rw [mulVec_zero, zero_smul]⟩
  | add y z _ _ hy hz =>
    obtain ⟨w, hw⟩ := hy
    obtain ⟨w', hw'⟩ := hz
    exact ⟨w + w', by rw [mulVec_add, hw, hw', add_smul]⟩
  | smul t y _ hy =>
    obtain ⟨w, hw⟩ := hy
    exact ⟨t • w, by rw [mulVec_smul, hw, smul_eq_mul, mul_smul]⟩

/-- **The sequence of maximal minors.** Let `A` have one more row than columns, and let the ideal of its
maximal minors contain a regular sequence `a`, `b`. Then `A` is injective, and its image is the kernel of
the map given by the signed maximal minors. -/
@[blueprint "scheme_grr.minor_sequence"]
theorem minor_sequence (A : Matrix (Fin (r + 1)) (Fin r) R) {a b : R}
    (ha : a ∈ Ideal.span (Set.range (signedMinor A))) (hb : b ∈ Ideal.span (Set.range (signedMinor A)))
    (ra : ∀ x, a * x = 0 → x = 0) (rb : ∀ x, a ∣ b * x → a ∣ x) :
    Function.Injective A.mulVecLin ∧
      Function.Exact A.mulVecLin (dotProductBilin R R (signedMinor A)) := by
  have ra' {ι : Type} (x : ι → R) (h : a • x = 0) : x = 0 := funext fun i => ra _ (congrFun h i)
  have inj (x : Fin r → R) (hx : A *ᵥ x = 0) : x = 0 :=
    ra' x (combine_eq_zero _ x (signedMinor_smul_eq_zero A x hx) ha)
  refine ⟨(injective_iff_map_eq_zero _).mpr inj, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · obtain ⟨w, hw⟩ := combine_mem A v (signedMinor_smul_mem A v hv) ha
    obtain ⟨w', hw'⟩ := combine_mem A v (signedMinor_smul_mem A v hv) hb
    have h : b • w - a • w' = 0 := inj _ (by
      rw [mulVec_sub, mulVec_smul, mulVec_smul, hw, hw', smul_smul, smul_smul, mul_comm, sub_self])
    have d (j) : a ∣ w j := rb _ ⟨w' j, sub_eq_zero.mp (congrFun h j)⟩
    choose u hu using d
    refine ⟨u, sub_eq_zero.mp (ra' _ ?_)⟩
    have hu' : w = a • u := funext hu
    rw [smul_sub, ← hw, hu', mulVecLin_apply, mulVec_smul, sub_self]
  · rintro ⟨x, rfl⟩
    exact signedMinor_mulVec A x

end HodgeAtoms.SchemeGRR
