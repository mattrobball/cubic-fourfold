module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import Mathlib.Algebra.DirectSum.Decomposition

public section

open scoped TensorProduct

local notation "EvenIdxB[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdxB[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}

namespace HodgeAtoms

/-- A linear level lift sends `1` to `1` when it sends the degree-zero unit
representative to `1` and that representative agrees with `algebraMap 1`. -/
theorem degreewiseCompletionLevelLift_linear_one
    {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul) (n : ℕ)
    {N : Type} [AddCommGroup N] [Module R N] [One N]
    (f : P →ₗ[R] N) (hf : ∀ x ∈ J n, f x = 0)
    (hone : f (((⟨(1 : P), q.one_mem⟩ : G 0)) : P) = (1 : N))
    (hunit : (⟨algebraMap R P 1, alg_mem 1⟩ : G 0) = ⟨(1 : P), q.one_mem⟩) :
    degreewiseCompletionLevelLift q n f hf (1 : degreewiseBulkCoordinateCompletion q) = 1 := by
  have hg :=
    (QuotientComponentProductData.scalarSequence_apply q 1 n).trans (q.scalar_mk n 1)
  have happ := degreewiseCompletionLevelLift_of q n f hf 0 (q.scalarSequence 1)
    ⟨algebraMap R P 1, alg_mem 1⟩ hg
  have h1 : (1 : degreewiseBulkCoordinateCompletion q) =
      degreewiseCompletionOf q 0 (q.scalarSequence 1) := rfl
  rw [h1, happ, hunit]
  exact hone

/-- The cone-bulk coefficient of `1`, at curve class `0` and the empty bulk monomial, is `1`. -/
theorem coneBulkCoefficient_one
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S]
    {GS : ℤ → Submodule R S} {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : BlowupCoefficientRings.ConeBulkCompletionData R S GS M degM wt d) :
    BlowupCoefficientRings.coneBulkCoefficient data (0 : M) (0, ∅)
        (1 : degreewiseBulkCoordinateCompletion data.quotData) = 1 := by
  have hB : ((MvPolynomial.basisMonomials EvenIdxB[d] R).tensorProduct
        (Finsupp.basisSingleOne (R := R) (ι := OddIdxB[d])).ExteriorAlgebra) (0, ∅) = 1 := by
    rw [Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials]
    have hfun : (fun s : EvenIdxB[d] →₀ ℕ => MvPolynomial.monomial s (1 : R)) 0 =
        MvPolynomial.monomial (0 : EvenIdxB[d] →₀ ℕ) (1 : R) := rfl
    rw [hfun, MvPolynomial.monomial_zero', MvPolynomial.C_1]
    have hext : (Finsupp.basisSingleOne (R := R) (ι := OddIdxB[d])).ExteriorAlgebra ∅ = 1 := by
      rw [ExteriorAlgebra.basis_apply]
      exact ExteriorAlgebra.ιMulti_zero_apply _
    rw [hext]
    exact (Algebra.TensorProduct.one_def (R := R) (A := MvPolynomial EvenIdxB[d] R)
      (B := ExteriorAlgebra R (OddIdxB[d] →₀ R))).symm
  refine Eq.trans (BlowupCoefficientRings.coneBulkCoefficient_eq_levelLift data 0 (0, ∅)
    (1 : degreewiseBulkCoordinateCompletion data.quotData)) ?_
  with_reducible refine degreewiseCompletionLevelLift_linear_one data.quotData _ _ (BlowupCoefficientRings.coneTensorCoefficient_eq_zero_of_mem data 0 (0, ∅)) ?_ ?_
  · change BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := S) (M := M) d 0 (0, ∅)
        (1 : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
          (MvPolynomial EvenIdxB[d] R ⊗[R] ExteriorAlgebra R (OddIdxB[d] →₀ R))) = 1
    rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def,
      BlowupCoefficientRings.coneTensorCoefficient_tmul, ← hB]
    simp only [Module.Basis.repr_self, Finsupp.single_eq_same,
      AddMonoidAlgebra.coeff_one_zero, one_smul]
  · apply Subtype.ext
    exact map_one _

/-- Truncation in a graded Laurent completion at the monomial `z^(nM) a^(2M)` of degree
zero (`(n : ℤ) = -degA`): every element is a Laurent polynomial image plus a multiple of
that monomial power. -/
theorem exists_polynomialMap_add_pow_mul {degA : ℤ} (hdegA : degA < 0)
    {K0 : Type} [CommRing K0] [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
    (p : BlowupCoefficientRings.LaurentCompletionPresentation ℂ 2 degA K0 G)
    (g : K0) (n M : ℕ) (hn : (n : ℤ) = -degA) :
    ∃ (q : LaurentPolynomial (Polynomial ℂ)) (h : K0),
      g = p.polynomialMap q +
        p.polynomialMap (LaurentPolynomial.C (Polynomial.X ^ (n * M)) *
          LaurentPolynomial.T (2 * (M : ℤ))) * h := by
  classical
  let : GradedAlgebra G :=
    { toDecomposition := p.isInternal.chooseDecomposition
      one_mem := p.one_mem
      mul_mem := fun {u v} _ _ hx hy => p.mul_mem u v ⟨_, hx⟩ ⟨_, hy⟩ }
  have hn' : (n : ℤ) + degA = 0 := by omega
  have hzero : ∀ (w : ℤ) (y : G w) (j : ℕ) (k : ℤ),
      w ≠ (j : ℤ) * 2 + k * degA → p.coefficient j k (y : K0) = 0 := by
    intro w y j k hne
    have hh := p.coefficient_eq_zero j k w ((p.degreeEquiv w).symm y) hne
    rwa [LinearEquiv.apply_symm_apply] at hh
  have hsum1 : ∀ (x : K0) (j : ℕ) (k : ℤ), p.coefficient j k x =
      p.coefficient j k (((DirectSum.decompose G x) ((j : ℤ) * 2 + k * degA)) : K0) := by
    intro x j k
    have hg : (DirectSum.coeAddMonoidHom G) (DirectSum.decompose G x) = x :=
      (DirectSum.decompose G).left_inv x
    conv_lhs => rw [← hg, ← DirectSum.sum_support_of (DirectSum.decompose G x)]
    rw [map_sum, map_sum, Finset.sum_eq_single ((j : ℤ) * 2 + k * degA)]
    · rw [DirectSum.coeAddMonoidHom_of]
    · intro w _ hw
      rw [DirectSum.coeAddMonoidHom_of]
      exact hzero w _ j k hw
    · intro hnot
      simp only [DFinsupp.notMem_support_iff.mp hnot, map_zero]
  have hKEY : ∀ (w : ℤ) (gw : G w), ∃ x : G w, ∀ j k,
      p.coefficient j k (x : K0) =
        p.coefficient (j + n * M) (k + 2 * (M : ℤ)) (gw : K0) := by
    intro w gw
    have hdeg : ∀ j k, p.coefficient (j + n * M) (k + 2 * (M : ℤ)) (gw : K0) ≠ 0 →
        (j : ℤ) * 2 + k * degA = w := by
      intro j k hc
      by_contra hne
      apply hc
      apply hzero w gw
      intro hw
      apply hne
      have hcast : ((j + n * M : ℕ) : ℤ) = (j : ℤ) + (n : ℤ) * (M : ℤ) := by
        push_cast
        ring
      rw [hcast] at hw
      linear_combination -hw - (2 * (M : ℤ)) * hn'
    exact exists_coefficient_eq_of_forall_finite p w
      (fun j k => p.coefficient (j + n * M) (k + 2 * (M : ℤ)) (gw : K0)) hdeg
      (fun m => finite_pairs_of_degree_eq hdegA w _ hdeg m)
  choose hh hhh using hKEY
  set h' : K0 := ∑ w ∈ (DirectSum.decompose G g).support,
    ((hh w (DirectSum.decompose G g w)) : K0) with hh'def
  have hcoeffh : ∀ j k, p.coefficient j k h' =
      p.coefficient (j + n * M) (k + 2 * (M : ℤ)) g := by
    intro j k
    have hsingle : p.coefficient j k h' =
        p.coefficient j k
          (((hh ((j : ℤ) * 2 + k * degA)
            (DirectSum.decompose G g ((j : ℤ) * 2 + k * degA))) : K0)) := by
      show p.coefficient j k (∑ w ∈ (DirectSum.decompose G g).support,
        ((hh w (DirectSum.decompose G g w)) : K0)) = _
      rw [map_sum, Finset.sum_eq_single ((j : ℤ) * 2 + k * degA)]
      · intro w _ hw
        exact hzero w _ j k hw
      · intro hnot
        rw [DFinsupp.notMem_support_iff.mp hnot, hhh]
        simp
    rw [hsingle, hhh]
    have hw0 : ((j + n * M : ℕ) : ℤ) * 2 + (k + 2 * (M : ℤ)) * degA =
        (j : ℤ) * 2 + k * degA := by
      have hcast : ((j + n * M : ℕ) : ℤ) = (j : ℤ) + (n : ℤ) * (M : ℤ) := by
        push_cast
        ring
      rw [hcast]
      linear_combination (2 * (M : ℤ)) * hn'
    rw [← hw0]
    rw [← hsum1 g (j + n * M) (k + 2 * (M : ℤ))]
  set uM : K0 := p.polynomialMap (LaurentPolynomial.C (Polynomial.X ^ (n * M)) *
    LaurentPolynomial.T (2 * (M : ℤ))) with huMdef
  set r : K0 := g - uM * h' with hrdef
  have hcoeffr : ∀ j k, p.coefficient j k r =
      if j < n * M then p.coefficient j k g else 0 := by
    intro j k
    have hshift : p.coefficient j k (uM * h') =
        if n * M ≤ j then p.coefficient (j - n * M) (k - 2 * (M : ℤ)) h' else 0 := by
      rw [huMdef]
      exact coefficient_polynomialMap_monomial_mul_general hdegA p (n * M) (2 * (M : ℤ)) j k h'
    rw [hrdef, map_sub, hshift, hcoeffh]
    by_cases hj : j < n * M
    · rw [ite_eq_left hj, ite_eq_right (by omega : ¬ n * M ≤ j), sub_zero]
    · rw [ite_eq_right hj, ite_eq_left (by omega : n * M ≤ j)]
      have e1 : j - n * M + n * M = j := Nat.sub_add_cancel (by omega)
      have e2 : k - 2 * (M : ℤ) + 2 * (M : ℤ) = k := by ring
      rw [e1, e2, sub_self]
  set W := (DirectSum.decompose G r).support with hWdef
  set B : ℕ := W.sup (fun w => w.natAbs) + 2 * (n * M) with hBdef
  have hfin : ∀ j k, p.coefficient j k r ≠ 0 →
      j < n * M ∧ -(B : ℤ) ≤ k ∧ k ≤ (B : ℤ) := by
    intro j k hc
    have hj : j < n * M := by
      by_contra hcon
      rw [hcoeffr, ite_eq_right hcon] at hc
      exact hc rfl
    set w0 : ℤ := (j : ℤ) * 2 + k * degA with hw0def
    have hw0mem : w0 ∈ W := by
      by_contra hcon
      rw [hWdef] at hcon
      have h0 : DirectSum.decompose G r w0 = 0 := DFinsupp.notMem_support_iff.mp hcon
      have hh0 := hsum1 r j k
      rw [← hw0def, h0, ZeroMemClass.coe_zero, map_zero] at hh0
      exact hc hh0
    have hwsup : w0.natAbs ≤ W.sup (fun w => w.natAbs) := Finset.le_sup hw0mem
    have hkbound : k.natAbs ≤ (k * degA).natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (ne_of_lt hdegA))
    have hkeq : k * degA = w0 - 2 * (j : ℤ) := by rw [hw0def]; ring
    have hbound : (k * degA).natAbs ≤ w0.natAbs + 2 * j := by
      rw [hkeq]
      calc (w0 - 2 * (j : ℤ)).natAbs ≤ w0.natAbs + (2 * (j : ℤ)).natAbs :=
            Int.natAbs_sub_le _ _
        _ = w0.natAbs + 2 * j := by
            rw [Int.natAbs_mul, Int.natAbs_natCast]
            rfl
    have hkB : k.natAbs ≤ B := by
      rw [hBdef]; exact le_trans (le_trans hkbound hbound) (by omega)
    have hk_ge : -(B : ℤ) ≤ k := by
      by_cases hkn : 0 ≤ k
      · omega
      · rw [Int.eq_neg_natAbs_of_nonpos (show k ≤ 0 by omega)]
        exact neg_le_neg (Int.ofNat_le.mpr hkB)
    have hk_le : k ≤ (B : ℤ) := le_trans Int.le_natAbs (Int.ofNat_le.mpr hkB)
    exact ⟨hj, hk_ge, hk_le⟩
  set sfin : Finset (ℕ × ℤ) :=
    (Finset.range (n * M)) ×ˢ (Finset.Icc (-(B : ℤ)) (B : ℤ)) with hsfindef
  set q : LaurentPolynomial (Polynomial ℂ) := ∑ jk ∈ sfin,
    LaurentPolynomial.C (Polynomial.C (p.coefficient jk.1 jk.2 r) *
      Polynomial.X ^ jk.1) * LaurentPolynomial.T jk.2 with hqdef
  have hcoeffq : ∀ j k, p.coefficient j k (p.polynomialMap q) =
      p.coefficient j k r := by
    intro j k
    have hmono : ∀ (a : ℂ) (j0 : ℕ) (k0 : ℤ),
        p.coefficient j k (p.polynomialMap
          (LaurentPolynomial.C (Polynomial.C a * Polynomial.X ^ j0) *
            LaurentPolynomial.T k0)) =
          if j0 = j ∧ k0 = k then a else 0 := by
      intro a j0 k0
      have hhomog : ∀ (k' : ℤ) (j' : ℕ),
          ((LaurentPolynomial.C (Polynomial.C a * Polynomial.X ^ j0) *
            LaurentPolynomial.T k0).coeff k').coeff j' ≠ 0 →
          (j' : ℤ) * 2 + k' * degA = (j0 : ℤ) * 2 + k0 * degA := by
        intro k' j' hne
        rw [LaurentPolynomial.coeff_C_mul_T] at hne
        by_cases hk : k0 = k'
        · rw [ite_eq_left hk] at hne
          subst hk
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hne
          by_cases hj : j' = j0
          · subst hj
            rfl
          · rw [ite_eq_right hj] at hne
            simp at hne
        · rw [ite_eq_right hk] at hne
          simp at hne
      rw [BlowupCoefficientRings.LaurentCompletionPresentation.coefficient_polynomialMap_of_homogeneous
        p _ _ hhomog j k, LaurentPolynomial.coeff_C_mul_T]
      by_cases hk : k0 = k
      · rw [ite_eq_left hk, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hj : j = j0
        · rw [ite_eq_left hj, ite_eq_left (show j0 = j ∧ k0 = k from ⟨hj.symm, hk⟩)]
          simp
        · rw [ite_eq_right hj, ite_eq_right (show ¬ (j0 = j ∧ k0 = k) from fun h => hj h.1.symm)]
          simp
      · rw [ite_eq_right hk, ite_eq_right (show ¬ (j0 = j ∧ k0 = k) from fun h => hk h.2)]
        rfl
    have hsumcoeff : p.coefficient j k (p.polynomialMap q) =
        ∑ jk ∈ sfin, (if jk.1 = j ∧ jk.2 = k then p.coefficient jk.1 jk.2 r else 0) := by
      rw [hqdef, map_sum, map_sum]
      refine Finset.sum_congr rfl fun jk _ => ?_
      exact hmono (p.coefficient jk.1 jk.2 r) jk.1 jk.2
    rw [hsumcoeff]
    by_cases hr0 : p.coefficient j k r = 0
    · rw [hr0]
      apply Finset.sum_eq_zero
      intro jk _
      split_ifs with hjk
      · rw [hjk.1, hjk.2]
        exact hr0
      · rfl
    · have hmem : (j, k) ∈ sfin := by
        rw [hsfindef, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
        obtain ⟨h1, h2, h3⟩ := hfin j k hr0
        exact ⟨h1, h2, h3⟩
      rw [Finset.sum_eq_single (j, k)]
      · simp
      · intro jk _ hjk
        split_ifs with hjk2
        · exact (hjk (Prod.ext hjk2.1 hjk2.2)).elim
        · rfl
      · intro hnot
        exact absurd hmem hnot
  refine ⟨q, h', ?_⟩
  have hqr : p.polynomialMap q = r := by
    have hh : p.polynomialMap q - r = 0 :=
      p.eq_zero_of_coefficient _ (fun j k => by rw [map_sub, hcoeffq j k, sub_self])
    exact sub_eq_zero.mp hh
  rw [hqr, hrdef]
  abel

end HodgeAtoms
