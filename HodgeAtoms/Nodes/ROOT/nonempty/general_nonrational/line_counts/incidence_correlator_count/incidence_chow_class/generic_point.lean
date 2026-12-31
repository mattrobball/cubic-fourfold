module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.smooth_cubic_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.restrict_alpha_caps.dehomog
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For any smooth cubic fourfold `F`, there exists a pair `(x₀, y₀) ∈ ℂ⁶ × ℂ⁶` with `F(y₀) = 0`,
`∑ k, x₀ k * ∂_k F(y₀) = 0`, all `y₀ k ≠ 0`, all `∂_k F(y₀) ≠ 0`, all `x₀ k ≠ 0`, and
`x₀ a * y₀ b ≠ x₀ b * y₀ a` for all `a ≠ b`. Such a point lies simultaneously in every standard
chart `O_{r, s, a, b, i}` (`a ≠ b`) of the tangent-hyperplane locus `W₂`. -/
lemma exists_smooth_cubic_generic_point
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    ∃ (x₀ y₀ : Fin 6 → ℂ),
      (∀ k : Fin 6, y₀ k ≠ 0) ∧
      (∀ k : Fin 6, MvPolynomial.eval y₀ (MvPolynomial.pderiv k F) ≠ 0) ∧
      MvPolynomial.eval y₀ F = 0 ∧
      (∑ k : Fin 6, x₀ k * MvPolynomial.eval y₀ (MvPolynomial.pderiv k F)) = 0 ∧
      (∀ k : Fin 6, x₀ k ≠ 0) ∧
      (∀ a b : Fin 6, a ≠ b → x₀ a * y₀ b - x₀ b * y₀ a ≠ 0) := by
  classical
  have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
  -- Helper: any nonzero `v ∈ ℂ⁶` with `F(v) = 0` has some `∂_k F(v) ≠ 0`.
  have hNoSing := smoothCubic_exists_pderiv_ne F hF hhom hSmooth
  -- Work on chart `s = 0`.
  let dehomog0 : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] MvPolynomial (Fin 5) ℂ :=
    MvPolynomial.aeval (Fin.insertNth (0 : Fin 6) (1 : MvPolynomial (Fin 5) ℂ) MvPolynomial.X)
  let f : MvPolynomial (Fin 5) ℂ := dehomog0 F
  have hPrime : (Ideal.span ({f} : Set (MvPolynomial (Fin 5) ℂ))).IsPrime :=
    (cubic_chart_dehomog_prime_and_jacobian F hF hhom hSmooth 0).1
  -- `f` has `totalDegree = 3` (cannot be `≤ 2`, else `X 0 ∣ F`, giving a singular point on `X 0 = Q = 0`).
  have hf_deg : f.totalDegree = 3 := smoothCubic_dehomog0_totalDegree F hF hhom hSmooth
  -- Now `dehomog0 (X k) ∉ span {f}` and `dehomog0 (pderiv k F) ∉ span {f}` for all `k`!
  have hNotMem : ∀ (G : MvPolynomial (Fin 6) ℂ) (d : ℕ), G.IsHomogeneous d → d ≤ 2 →
      G ≠ 0 → dehomog0 G ∉ Ideal.span ({f} : Set (MvPolynomial (Fin 5) ℂ)) :=
    smoothCubic_dehomog0_notMem F hF hhom hSmooth
  -- Check `pderiv k F ≠ 0` for all `k` (else `Pi.single k 1` is a singular point of `F`!).
  have hDerivNe : ∀ k : Fin 6, MvPolynomial.pderiv k F ≠ 0 := smoothCubic_pderiv_ne_zero F hF hhom hSmooth
  -- Product of all 6 coordinates and all 6 partial derivatives is not in the prime ideal `(f)`.
  let Pprod : MvPolynomial (Fin 5) ℂ :=
    (∏ k : Fin 6, dehomog0 (MvPolynomial.X k)) *
      (∏ k : Fin 6, dehomog0 (MvPolynomial.pderiv k F))
  have hPnotMem : Pprod ∉ Ideal.span ({f} : Set (MvPolynomial (Fin 5) ℂ)) := by
    refine hPrime.mul_notMem ?_ ?_
    · rw [hPrime.prod_mem_iff]; push Not
      intro k _
      exact hNotMem (MvPolynomial.X k) 1 (MvPolynomial.isHomogeneous_X ℂ k) (by omega)
        (MvPolynomial.X_ne_zero k)
    · rw [hPrime.prod_mem_iff]; push Not
      intro k _
      have hhomD : (MvPolynomial.pderiv k F).IsHomogeneous 2 := by
        intro d hd
        rw [MvPolynomial.coeff_pderiv] at hd
        have hd' : F.coeff (d + Finsupp.single k 1) ≠ 0 := fun h0 => by
          rw [h0, zero_mul] at hd; exact hd rfl
        have h3 := hhomF hd'
        simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h3 ⊢
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl] at h3
        omega
      exact hNotMem (MvPolynomial.pderiv k F) 2 hhomD (by omega) (hDerivNe k)
  -- By Nullstellensatz, there exists `a₀ ∈ V(f)` with `Pprod(a₀) ≠ 0`!
  have hNotRad : Pprod ∉ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ
      (Ideal.span ({f} : Set (MvPolynomial (Fin 5) ℂ)))) := by
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hPrime.radical]
    exact hPnotMem
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hNotRad
  push Not at hNotRad
  obtain ⟨a₀, ha₀_mem, ha₀_ne⟩ := hNotRad
  let y₀ : Fin 6 → ℂ := Fin.insertNth 0 1 a₀
  have hEvalY : ∀ G : MvPolynomial (Fin 6) ℂ, MvPolynomial.eval a₀ (dehomog0 G) = MvPolynomial.eval y₀ G := by
    intro G
    change ((MvPolynomial.aeval a₀).comp dehomog0) G = MvPolynomial.aeval y₀ G
    congr 1; apply MvPolynomial.algHom_ext; intro k
    simp only [AlgHom.comp_apply, dehomog0, MvPolynomial.aeval_X]
    induction k using Fin.cases with
    | zero => simp [y₀, Fin.insertNth_apply_same]
    | succ i => simp [y₀, Fin.insertNth_apply_succAbove]
  have hyF : MvPolynomial.eval y₀ F = 0 := by
    rw [← hEvalY F]
    exact (MvPolynomial.mem_zeroLocus_iff.mp ha₀_mem) f (Ideal.subset_span rfl)
  have hPval : (∏ k : Fin 6, y₀ k) * (∏ k : Fin 6, MvPolynomial.eval y₀ (MvPolynomial.pderiv k F)) ≠ 0 := by
    simpa [Pprod, map_mul, map_prod, hEvalY] using ha₀_ne
  have hyNe : ∀ k : Fin 6, y₀ k ≠ 0 := fun k => by
    have h1 := left_ne_zero_of_mul hPval
    exact fun hk => h1 (Finset.prod_eq_zero (Finset.mem_univ k) hk)
  have hdNe : ∀ k : Fin 6, MvPolynomial.eval y₀ (MvPolynomial.pderiv k F) ≠ 0 := fun k => by
    have h2 := right_ne_zero_of_mul hPval
    exact fun hk => h2 (Finset.prod_eq_zero (Finset.mem_univ k) hk)
  -- Now construct `x₀ k = λ_k(t₀) * y₀ k` via distinct polynomials `λ_0, X, X^2, X^3, X^4, X^5`!
  let c : Fin 6 → ℂ := fun k => MvPolynomial.eval y₀ (MvPolynomial.pderiv k F) * y₀ k
  have hcNe : ∀ k : Fin 6, c k ≠ 0 := fun k => mul_ne_zero (hdNe k) (hyNe k)
  let lam : Fin 6 → Polynomial ℂ := Fin.cases
    (-(∑ i : Fin 5, Polynomial.C (c (Fin.succ i) / c 0) * Polynomial.X ^ ((i : ℕ) + 1)))
    (fun i : Fin 5 => Polynomial.X ^ ((i : ℕ) + 1))
  have hSumLam : ∑ k : Fin 6, Polynomial.C (c k) * lam k = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [lam, Fin.cases_zero, Fin.cases_succ, mul_neg, Finset.mul_sum]
    have hterm : ∀ i : Fin 5, Polynomial.C (c 0) *
        (Polynomial.C (c (Fin.succ i) / c 0) * Polynomial.X ^ ((i : ℕ) + 1)) =
        Polynomial.C (c (Fin.succ i)) * Polynomial.X ^ ((i : ℕ) + 1) := fun i => by
      rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ (hcNe 0)]
    simp_rw [hterm]
    exact neg_add_cancel _
  have hLamNe0 : ∀ k : Fin 6, lam k ≠ 0 := by
    intro k
    induction k using Fin.cases with
    | zero =>
      intro h0
      have hc1 := congrArg (Polynomial.lcoeff ℂ 1) h0
      simp only [lam, Fin.cases_zero, map_neg, map_zero, neg_eq_zero, map_sum,
        Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc1
      rw [Finset.sum_eq_single (0 : Fin 5)] at hc1
      · simp [div_eq_zero_iff, hcNe 1, hcNe 0] at hc1
      · intro i _ hi
        have hne : (1 : ℕ) ≠ (i : ℕ) + 1 := by omega
        rw [ite_eq_right (fun h => absurd h hne), mul_zero]
      · intro h; exact absurd (Finset.mem_univ 0) h
    | succ i => exact pow_ne_zero _ Polynomial.X_ne_zero
  have hLamDiff : ∀ a b : Fin 6, a ≠ b → lam a - lam b ≠ 0 := by
    intro a b hab hsub
    have heq : lam a = lam b := sub_eq_zero.mp hsub
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact hab rfl
      | succ j =>
        -- Pick `i : Fin 5` with `i ≠ j` (since `5 ≥ 2`) and compare `coeff (i + 1)`!
        let i : Fin 5 := if j = 0 then 1 else 0
        have hij : i ≠ j := by
          dsimp only [i]
          split_ifs with h
          · subst h; decide
          · exact Ne.symm h
        have hci := congrArg (Polynomial.lcoeff ℂ ((i : ℕ) + 1)) heq
        simp only [lam, Fin.cases_zero, Fin.cases_succ, map_neg, map_sum,
          Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hci
        have hne_ij : (i : ℕ) + 1 ≠ (j : ℕ) + 1 := fun h => hij (Fin.ext (by omega))
        rw [ite_eq_right (fun h => absurd h hne_ij), neg_eq_zero, Finset.sum_eq_single i] at hci
        · simp [div_eq_zero_iff, hcNe (Fin.succ i), hcNe 0] at hci
        · intro i' _ hi'
          have hne' : (i : ℕ) + 1 ≠ (i' : ℕ) + 1 := fun h => hi' (Fin.ext (by omega))
          rw [ite_eq_right (fun h => absurd h hne'), mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
    | succ i =>
      induction b using Fin.cases with
      | zero =>
        let i' : Fin 5 := if i = 0 then 1 else 0
        have hi' : i' ≠ i := by
          dsimp only [i']
          split_ifs with h
          · subst h; decide
          · exact Ne.symm h
        have hci := congrArg (Polynomial.lcoeff ℂ ((i' : ℕ) + 1)) heq.symm
        simp only [lam, Fin.cases_zero, Fin.cases_succ, map_neg, map_sum,
          Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hci
        have hne_ii : (i' : ℕ) + 1 ≠ (i : ℕ) + 1 := fun h => hi' (Fin.ext (by omega))
        rw [ite_eq_right (fun h => absurd h hne_ii), neg_eq_zero, Finset.sum_eq_single i'] at hci
        · simp [div_eq_zero_iff, hcNe (Fin.succ i'), hcNe 0] at hci
        · intro k _ hk
          have hne' : (i' : ℕ) + 1 ≠ (k : ℕ) + 1 := fun h => hk (Fin.ext (by omega))
          rw [ite_eq_right (fun h => absurd h hne'), mul_zero]
        · intro h; exact absurd (Finset.mem_univ i') h
      | succ j =>
        have hci := congrArg (fun p : Polynomial ℂ => p.coeff ((i : ℕ) + 1)) heq
        simp only [lam, Fin.cases_succ, Polynomial.coeff_X_pow] at hci
        have hne_ij : (i : ℕ) + 1 ≠ (j : ℕ) + 1 := fun h => hab (congrArg Fin.succ (Fin.ext (by omega)))
        simp only [↓reduceIte, ite_eq_right (fun h => absurd h hne_ij)] at hci
        exact one_ne_zero hci
  let Qpoly : Polynomial ℂ :=
    (∏ k : Fin 6, lam k) * (∏ p ∈ (Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 ≠ p.2)),
      (lam p.1 - lam p.2))
  have hQne : Qpoly ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => hLamNe0 k)
      (Finset.prod_ne_zero_iff.mpr fun p hp => hLamDiff p.1 p.2 (Finset.mem_filter.mp hp).2)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℂ, Qpoly.eval t₀ ≠ 0 := by
    obtain ⟨t₀, ht₀⟩ := (Set.infinite_univ.diff (Finset.finite_toSet Qpoly.roots.toFinset)).nonempty
    exact ⟨t₀, fun h => ht₀.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQne).mpr h))⟩
  rw [Polynomial.eval_mul] at ht₀
  let x₀ : Fin 6 → ℂ := fun k => (lam k).eval t₀ * y₀ k
  refine ⟨x₀, y₀, hyNe, hdNe, hyF, ?_, ?_, ?_⟩
  · have h0 := congrArg (Polynomial.evalRingHom t₀) hSumLam
    simp only [map_sum, map_mul, map_zero, Polynomial.coe_evalRingHom, Polynomial.eval_C] at h0
    convert h0 using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [x₀, c]; ring
  · intro k
    have h1 := left_ne_zero_of_mul ht₀
    rw [Polynomial.eval_prod] at h1
    have hlamk : (lam k).eval t₀ ≠ 0 := fun h => h1 (Finset.prod_eq_zero (Finset.mem_univ k) h)
    exact mul_ne_zero hlamk (hyNe k)
  · intro a b hab
    have h2 := right_ne_zero_of_mul ht₀
    rw [Polynomial.eval_prod] at h2
    have hdiff : (lam a - lam b).eval t₀ ≠ 0 := fun h =>
      h2 (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩) h)
    rw [Polynomial.eval_sub] at hdiff
    have hfac : x₀ a * y₀ b - x₀ b * y₀ a = ((lam a).eval t₀ - (lam b).eval t₀) * (y₀ a * y₀ b) := by
      dsimp only [x₀]; ring
    rw [hfac]
    exact mul_ne_zero hdiff (mul_ne_zero (hyNe a) (hyNe b))

end HodgeAtoms.IncidenceChowClass

end
