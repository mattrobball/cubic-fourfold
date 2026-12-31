module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.word_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_1
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.stageLambda.api
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

public section

open scoped TensorProduct BigOperators

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (degΓ : Γ →+ ℤ)
  (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) {H : Type} [Ring H] [Algebra ℂ H]
  {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ H) (deg : I → ℕ)

theorem stageLambda_pow_one (n k : ℕ) :
    stageLambda (Γ := Γ) ω degx pos n 1 ^ k = stageLambda ω degx pos n k := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [pow_succ, ih, stageLambda_mul]

theorem aeval_stageLambda_central (n : ℕ) (f : Polynomial ℂ) (s : Stage ω degx pos n) :
    Polynomial.aeval (stageLambda (Γ := Γ) ω degx pos n 1) f * s =
      s * Polynomial.aeval (stageLambda ω degx pos n 1) f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, mul_add, hp, hq]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, stageLambda_pow_one, ← Algebra.smul_def, smul_mul_assoc,
      mul_smul_comm, stageLambda_comm]

theorem aeval_stageLambda_mem (hΓ : ∀ d, Even (degΓ d)) (n : ℕ) (f : Polynomial ℂ) :
    Polynomial.aeval (stageLambda (Γ := Γ) ω degx pos n 1) f ∈ stageParity degΓ ω degx pos n 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial k c =>
    rw [Polynomial.aeval_monomial, stageLambda_pow_one, ← Algebra.smul_def]
    exact stageParity_smul degΓ ω degx pos n 0 c _ (stageLambda_mem_stageParity degΓ ω degx pos hΓ n k)

/-- The correlator of a stage at coefficients of `t` and one basis class, in coordinates. -/
theorem stageCorrelator_snoc (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → Polynomial ℂ)
    (n : ℕ) (t : LoopStage ω degx pos H n)
    (ht : ∀ k a, loopCoord ω degx pos φ n k a t ∈ stageParity degΓ ω degx pos n ((deg a : ℤ) : ZMod 2))
    (m : ℕ) (d : Γ) (k : Fin m → ℕ) (i : I) (k₀ : ℕ) :
    stageCorrelator degΓ ω degx pos corr φ deg n d
        (Fin.snoc (α := fun _ => Stage ω degx pos n ⊗[ℂ] H)
          (fun j => loopCoeff ω degx pos n (k j : ℤ) t) (1 ⊗ₜ[ℂ] φ i))
        (Fin.snoc (α := fun _ => ℕ) k k₀) =
      ∑ w : Fin m → I, wordProd (fun j => (deg (w j) : ℤ))
          (fun j => loopCoord ω degx pos φ n (k j : ℤ) (w j) t) *
        Polynomial.aeval (stageLambda ω degx pos n 1)
          (corr (m + 1) d (fun j => φ ((Fin.snoc (α := fun _ => I) w i : Fin (m + 1) → I) j))
            (Fin.snoc (α := fun _ => ℕ) k k₀)) := by
  have hrepr : ∀ e, (φ.baseChange (Stage ω degx pos n)).repr (1 ⊗ₜ[ℂ] φ i) e =
      if e = i then 1 else 0 := fun e => by
    rw [Module.Basis.baseChange_repr_tmul, φ.repr_self, Finsupp.single_apply]
    by_cases h : e = i
    · simp [h]
    · simp [h, Ne.symm h]
  rw [stageCorrelator_def, ← (Fin.snocEquiv fun _ : Fin (m + 1) => I).sum_comp,
    Fintype.sum_prod_type, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun w _ => ?_
    have hw : (Fin.snocEquiv fun _ : Fin (m + 1) => I) (i, w) = Fin.snoc (α := fun _ => I) w i := rfl
    rw [hw]
    congr 1
    rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
    have hlast : stageTwist degΓ ω degx pos (∑ l : Fin (m + 1), if l < Fin.last m then
        (deg ((Fin.snoc (α := fun _ => I) w i : Fin (m + 1) → I) l) : ℤ) else 0) n
        ((φ.baseChange (Stage ω degx pos n)).repr
          ((Fin.snoc (α := fun _ => Stage ω degx pos n ⊗[ℂ] H)
            (fun j => loopCoeff ω degx pos n (k j : ℤ) t) (1 ⊗ₜ[ℂ] φ i) :
              Fin (m + 1) → Stage ω degx pos n ⊗[ℂ] H) (Fin.last m))
          ((Fin.snoc (α := fun _ => I) w i : Fin (m + 1) → I) (Fin.last m))) = 1 := by
      rw [Fin.snoc_last, Fin.snoc_last, hrepr, ite_eq_left rfl,
        stageTwist_of_mem degΓ ω degx pos _ n 0 1 (one_mem_quotientPiece degΓ ω degx pos n)]
      simp
    rw [hlast, mul_one]
    have hprod := prod_ofFn_twist 0 (fun j => (deg (w j) : ℤ))
      fun j => loopCoord ω degx pos φ n (k j : ℤ) (w j) t
    rw [ite_eq_right (by simp), one_smul] at hprod
    rw [← hprod]
    congr 1
    refine congrArg _ (funext fun j => ?_)
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, ← loopCoord_def,
      stageTwist_of_parity degΓ ω degx pos _ (deg (w j) : ℤ) n _ (ht _ _), Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_lt_castSucc_iff, Fin.snoc_castSucc, zero_add,
      (Fin.castSucc_lt_last j).not_gt, ite_false, add_zero]
  · intro e _ he
    refine Finset.sum_eq_zero fun w _ => ?_
    have hw : (Fin.snocEquiv fun _ : Fin (m + 1) => I) (e, w) = Fin.snoc (α := fun _ => I) w e := rfl
    rw [hw, List.ofFn_succ_last, List.prod_append, List.prod_singleton, Fin.snoc_last, Fin.snoc_last,
      hrepr, ite_eq_right he, map_zero, mul_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem central_swap {S : Type*} [Ring S] (c : S) (hc : ∀ s, c * s = s * c) (s x : S) :
    c * (s * x) = s * (c * x) := by
  rw [← mul_assoc, hc, mul_assoc]

/-- The coordinates of a term of the J-function. -/
theorem loopCoord_jTerm (hΓ : ∀ d, Even (degΓ d)) (n : ℕ)
    (hP : IsSuperParity (stageParity degΓ ω degx pos n))
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → Polynomial ℂ)
    (hcp : ∀ m d (w : Fin m → I) k, Odd (∑ i, deg (w i)) → corr m d (fun i => φ (w i)) k = 0)
    (φd : I → H) (N : ℕ) (c : ℕ → H) (t : LoopStage ω degx pos H n)
    (ht : ∀ k a, loopCoord ω degx pos φ n k a t ∈ stageParity degΓ ω degx pos n ((deg a : ℤ) : ZMod 2))
    (m : ℕ) (d : Γ) (k : Fin m → ℕ) (i : I) (k₀ : ℕ) (κ : ℤ) (b : I) :
    loopCoord ω degx pos φ n κ b (jTerm degΓ ω degx pos corr φ deg φd N c n t ⟨m, d, k, i, k₀⟩) =
      if κ = -(k₀ : ℤ) - 1 then ((m.factorial : ℂ)⁻¹) • ∑ w : Fin m → I,
        wordProd (fun j => (deg (w j) : ℤ))
          (fun j => ((-1 : ℤ) ^ k j) • loopCoord ω degx pos φ n (k j : ℤ) (w j) t) *
        (Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx 0 d) *
          Polynomial.aeval (stageLambda ω degx pos n 1) ((-1) ^ deg i *
            ((∑ j ∈ Finset.range (N + 1), Polynomial.monomial j (φ.repr (c j * φd i) b)) *
              corr (m + 1) d (fun j => φ ((Fin.snoc (α := fun _ => I) w i : Fin (m + 1) → I) j))
                (Fin.snoc (α := fun _ => ℕ) k k₀)))) else 0 := by
  rw [jTerm_def, map_sum]
  simp only [loopCoord_tmul, HahnSeries.coeff_single]
  split_ifs with hκ
  swap
  · exact Finset.sum_eq_zero fun j _ => smul_zero _
  rw [stageCorrelator_snoc degΓ ω degx pos φ deg corr n t ht m d k i k₀]
  set Q := Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx 0 d) with hQdef
  have hQc : ∀ s, Q * s = s * Q := monomial_central ω degx pos n 0 d
  have hQ0 : Q ∈ stageParity degΓ ω degx pos n 0 :=
    polyMonomial_mem_stageParity degΓ ω degx pos hΓ n 0 d
  set E : (Fin m → I) → Polynomial ℂ := fun w =>
    corr (m + 1) d (fun j => φ ((Fin.snoc (α := fun _ => I) w i : Fin (m + 1) → I) j))
      (Fin.snoc (α := fun _ => ℕ) k k₀) with hE
  set X : (Fin m → I) → Stage ω degx pos n := fun w => wordProd (fun j => (deg (w j) : ℤ))
    (fun j => loopCoord ω degx pos φ n (k j : ℤ) (w j) t) with hX
  set ev : Polynomial ℂ →ₐ[ℂ] Stage ω degx pos n :=
    Polynomial.aeval (stageLambda ω degx pos n 1) with hev
  have hevc : ∀ f s, ev f * s = s * ev f := aeval_stageLambda_central ω degx pos n
  -- the sign of the last insertion
  have htw : stageTwist degΓ ω degx pos (deg i : ℤ) n
      (((m.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, k j)) • Q * ∑ w, X w * ev (E w)) =
        ev ((-1) ^ deg i) * (((m.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, k j)) • Q * ∑ w, X w * ev (E w)) := by
    rw [Finset.mul_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hodd : Odd (∑ j, deg ((Fin.snoc (α := fun _ => I) w i : Fin (m + 1) → I) j))
    · have h0 : E w = 0 := hcp (m + 1) d _ _ hodd
      rw [h0, map_zero, mul_zero, mul_zero, map_zero, mul_zero]
    · have hmem : ((m.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, k j)) • Q * (X w * ev (E w)) ∈
          stageParity degΓ ω degx pos n ((∑ j, (deg (w j) : ℤ) : ℤ) : ZMod 2) := by
        have h1 := hP.mul_mem _ _ _ _ (wordProd_mem hP (fun j => (deg (w j) : ℤ)) _
          fun j => ht (k j : ℤ) (w j)) (aeval_stageLambda_mem degΓ ω degx pos hΓ n (E w))
        have h2 := hP.mul_mem _ _ _ _ (stageParity_smul degΓ ω degx pos n 0
          ((m.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, k j)) Q hQ0) h1
        rwa [add_zero, zero_add] at h2
      rw [stageTwist_of_parity degΓ ω degx pos _ _ n _ hmem]
      rw [Fin.sum_univ_castSucc] at hodd
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hodd
      have hcast : (∑ j, (deg (w j) : ℤ)) = ((∑ j, deg (w j) : ℕ) : ℤ) := by push_cast; rfl
      simp only [hcast, Int.odd_natCast]
      rcases Nat.even_or_odd (deg i) with he | ho
      · rw [he.neg_one_pow, map_one, one_mul, ite_eq_right fun h => Nat.not_odd_iff_even.mpr he h.1,
          one_smul]
      · have h3 : Odd (∑ j, deg (w j)) := by
          by_contra h4
          exact hodd ((Nat.not_odd_iff_even.mp h4).add_odd ho)
        rw [ho.neg_one_pow, ite_eq_left ⟨ho, h3⟩, map_neg, map_one, neg_one_mul, neg_one_smul]
  rw [htw]
  -- the matrix of the dual classes
  have hA : ∀ s, ∑ j ∈ Finset.range (N + 1), φ.repr (c j * φd i) b •
      (stageLambda ω degx pos n j * s) =
      ev (∑ j ∈ Finset.range (N + 1), Polynomial.monomial j (φ.repr (c j * φd i) b)) * s := by
    intro s
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hev, Polynomial.aeval_monomial, stageLambda_pow_one, ← Algebra.smul_def, smul_mul_assoc]
  rw [hA]
  set A := ∑ j ∈ Finset.range (N + 1), Polynomial.monomial j (φ.repr (c j * φd i) b)
  rw [Finset.smul_sum, smul_mul_assoc, Finset.mul_sum, Finset.smul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hsgn : wordProd (fun j => (deg (w j) : ℤ))
      (fun j => ((-1 : ℤ) ^ k j) • loopCoord ω degx pos φ n (k j : ℤ) (w j) t) =
      ((-1 : ℂ) ^ (∑ j, k j)) • X w := by
    rw [wordProd_zsmul, Finset.prod_pow_eq_pow_sum, ← Int.cast_smul_eq_zsmul ℂ]
    push_cast
    rfl
  rw [hsgn, map_mul, map_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul]
  congr 1
  rw [central_swap Q hQc, central_swap _ (hevc ((-1) ^ deg i)) (X w),
    central_swap _ (hevc A) (X w), central_swap _ (hevc A), central_swap _ (hevc A) Q,
    central_swap _ (hevc ((-1) ^ deg i)) Q]

end HodgeAtoms.QRR
