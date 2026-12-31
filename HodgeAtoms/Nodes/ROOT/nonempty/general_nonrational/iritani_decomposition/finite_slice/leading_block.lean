module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import Mathlib.LinearAlgebra.Matrix.ToLin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.fourier_block_invertibility
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RootsOfUnity.Complex

public section

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

/-- A square matrix over `ℂ` which is the identity on a first block, zero to its right, and a
copy of one invertible matrix for every center class on the second block, is invertible. -/
theorem isUnit_of_block_copies {IH E IZ : Type*} {n : ℕ} [Fintype (IH ⊕ E)]
    [DecidableEq (IH ⊕ E)] (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M)
    (φ : Fin n × IZ ≃ E) (J : Matrix (IH ⊕ E) (IH ⊕ E) ℂ)
    (h1 : ∀ i, J (Sum.inl i) (Sum.inl i) = 1)
    (h2 : ∀ i j, i ≠ j → J (Sum.inl i) (Sum.inl j) = 0)
    (h3 : ∀ i e, J (Sum.inl i) (Sum.inr e) = 0)
    (h4 : ∀ j l z, J (Sum.inr (φ (j, z))) (Sum.inr (φ (l, z))) = M j l)
    (h5 : ∀ j l z w, z ≠ w → J (Sum.inr (φ (j, z))) (Sum.inr (φ (l, w))) = 0) :
    IsUnit J := by
  classical
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin J)).mpr fun v hv => ?_
  have h (a : IH ⊕ E) : ∑ x, J a x * v x = 0 := congrFun hv a
  have hl (i : IH) : v (Sum.inl i) = 0 := by
    have h0 := h (Sum.inl i)
    rw [Finset.sum_eq_single (Sum.inl i) (fun x _ hx => ?_)
      (fun hx => absurd (Finset.mem_univ _) hx), h1, one_mul] at h0
    · exact h0
    · rcases x with j | e
      · rw [h2 i j fun hij => hx (congrArg Sum.inl hij.symm), zero_mul]
      · rw [h3, zero_mul]
  have hr (z : IZ) : (fun l : Fin n => v (Sum.inr (φ (l, z)))) = 0 := by
    refine Matrix.mulVec_injective_iff_isUnit.mpr hM ?_
    rw [Matrix.mulVec_zero]
    funext j
    refine Eq.trans ?_ (h (Sum.inr (φ (j, z))))
    refine Fintype.sum_of_injective (fun l : Fin n => (Sum.inr (φ (l, z)) : IH ⊕ E))
      (fun a b hab => congrArg Prod.fst (φ.injective (Sum.inr_injective hab))) _ _
      (fun x hx => ?_) fun l => by rw [h4]
    rcases x with i | e
    · rw [hl, mul_zero]
    · obtain ⟨⟨l, w⟩, rfl⟩ := φ.surjective e
      rw [h5 j l z w fun hzw => hx ⟨l, by rw [hzw]⟩, zero_mul]
  funext x
  rcases x with i | e
  · exact hl i
  · obtain ⟨⟨l, w⟩, rfl⟩ := φ.surjective e
    exact congrFun (hr w) l

/-- The leading exceptional entries `(-1)^l λ_j^(l+1)` form an invertible matrix, and so does
the matrix `ζ^(-j(l+1))` with `ζ = exp(2πi/(r-1))`, which is the identity for `r = 2`. -/
theorem lambdaPhase_block_isUnit (r : ℕ) (hr : 2 ≤ r) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (((r - 1 : ℕ) : ℂ)))
    let F : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ :=
      Matrix.of fun j l => (ζ ^ (j.val * (l.val + 1)))⁻¹
    IsUnit (Matrix.of fun j l : Fin (r - 1) =>
      (-1 : ℂ) ^ l.val * lambdaPhase r j.val ^ (l.val + 1)) ∧ IsUnit F ∧ (r = 2 → F = 1) := by
  intro ζ F
  have hn : 0 < r - 1 := by omega
  have hprim : IsPrimitiveRoot ζ (r - 1) := Complex.isPrimitiveRoot_exp (r - 1) hn.ne'
  have hF : IsUnit F := (fourier_block_invertibility hn hprim).1
  refine ⟨?_, hF, fun h2 => ?_⟩
  · let c : ℂ := Complex.exp (-(Real.pi * r / ((r : ℂ) - 1)) * Complex.I)
    let d : Fin (r - 1) → ℂ := fun l => (-1 : ℂ) ^ l.val * c ^ (l.val + 1)
    have hc : c ≠ 0 := Complex.exp_ne_zero _
    have hd : IsUnit (Matrix.diagonal d) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
      exact (Finset.prod_ne_zero_iff.mpr fun l _ => mul_ne_zero
        (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hc)).isUnit
    have hr1 : (r : ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast (show r ≠ 1 by omega)
    have hcast : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hlam (j : ℕ) : lambdaPhase r j = (ζ ^ j)⁻¹ * c := by
      show Complex.exp _ = (Complex.exp _ ^ j)⁻¹ * Complex.exp _
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add, hcast]
      congr 1
      push_cast
      field_simp
      ring
    refine (congrArg IsUnit ?_).mpr (hF.mul hd)
    ext j l
    rw [Matrix.mul_diagonal]
    show (-1 : ℂ) ^ l.val * lambdaPhase r j.val ^ (l.val + 1) =
      (ζ ^ (j.val * (l.val + 1)))⁻¹ * ((-1 : ℂ) ^ l.val * c ^ (l.val + 1))
    rw [hlam, mul_pow, inv_pow, ← pow_mul]
    ring
  · subst h2
    have h1 : ζ = 1 := (pow_one ζ).symm.trans hprim.pow_eq_one
    ext j l
    show (ζ ^ (j.val * (l.val + 1)))⁻¹ = _
    rw [h1, one_pow, inv_one, show j = l from Fin.ext (by omega), Matrix.one_apply_eq]

end HodgeAtoms
