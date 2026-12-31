module

public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient.order.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.virtual_rank
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped LaurentPolynomial

namespace HodgeAtoms

/-- From a nonzero sum in a commutative additive monoid, one term is nonzero. -/
lemma exists_of_finsupp_sum_ne_zero {α M N : Type*} [Zero M] [AddCommMonoid N]
    {f : α →₀ M} {g : α → M → N} (h : f.sum g ≠ 0) :
    ∃ a ∈ f.support, g a (f a) ≠ 0 := by
  classical
  by_contra hnone
  apply h
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun a ha => ?_
  by_contra hne
  exact hnone ⟨a, ha, hne⟩

/-- Coefficients of a product of Laurent polynomials are bounded above by the sum of the bounds
on the two factors. -/
lemma laurentCoeffLE_mul {R : Type*} [Semiring R] {f g : LaurentPolynomial R} {a b : ℤ}
    (hf : ∀ k, f.coeff k ≠ 0 → k ≤ a) (hg : ∀ k, g.coeff k ≠ 0 → k ≤ b) :
    ∀ k, (f * g).coeff k ≠ 0 → k ≤ a + b := by
  classical
  intro k hk
  rw [AddMonoidAlgebra.coeff_mul] at hk
  obtain ⟨m₁, hm₁, hinner⟩ := exists_of_finsupp_sum_ne_zero hk
  obtain ⟨m₂, hm₂, hterm⟩ := exists_of_finsupp_sum_ne_zero hinner
  by_cases hsum : m₁ + m₂ = k
  · have hterm' : f.coeff m₁ * g.coeff m₂ ≠ 0 := by simpa [hsum] using hterm
    have hfa : f.coeff m₁ ≠ 0 := fun h0 => hterm' (by rw [h0, zero_mul])
    have hgb : g.coeff m₂ ≠ 0 := fun h0 => hterm' (by rw [h0, mul_zero])
    have h1 := hf m₁ hfa
    have h2 := hg m₂ hgb
    omega
  · simp [hsum] at hterm

/-- Coefficients of a sum of Laurent polynomials are bounded above by the maximum of the
bounds on the summands. -/
lemma laurentCoeffLE_add {R : Type*} [Ring R] {f g : LaurentPolynomial R} {a b : ℤ}
    (hf : ∀ k, f.coeff k ≠ 0 → k ≤ a) (hg : ∀ k, g.coeff k ≠ 0 → k ≤ b) :
    ∀ k, (f + g).coeff k ≠ 0 → k ≤ max a b := by
  intro k hk
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hk
  by_cases h1 : f.coeff k ≠ 0
  · exact le_max_of_le_left (hf k h1)
  · have hf0 : f.coeff k = 0 := not_not.mp h1
    have h2 : g.coeff k ≠ 0 := by
      intro h2
      exact hk (by rw [hf0, h2, add_zero])
    exact le_max_of_le_right (hg k h2)

/-- Coefficients of a constant Laurent polynomial have exponent at most zero. -/
lemma laurentCoeffLE_C {R : Type*} [Semiring R] (a : R) :
    ∀ k, (LaurentPolynomial.C a : LaurentPolynomial R).coeff k ≠ 0 → k ≤ 0 := by
  intro k hk
  rw [LaurentPolynomial.C_apply] at hk
  by_cases hk0 : k = 0
  · omega
  · simp [hk0] at hk

/-- Coefficients of a Laurent monomial `a T^n` have exponent at most `n`. -/
lemma laurentCoeffLE_C_mul_T {R : Type*} [Semiring R] (a : R) (n : ℤ) :
    ∀ k, (LaurentPolynomial.C a * LaurentPolynomial.T n : LaurentPolynomial R).coeff k ≠ 0 →
      k ≤ n := by
  intro k h
  rw [LaurentPolynomial.coeff_C_mul_T] at h
  by_cases hnk : n = k
  · omega
  · simp [hnk] at h

/-- Powers of `-1` in a Laurent polynomial ring have coefficients only in exponent at most
zero. -/
lemma laurentCoeffLE_neg_one_pow {R : Type*} [Ring R] (N : ℕ) :
    ∀ k, ((-1 : LaurentPolynomial R) ^ N).coeff k ≠ 0 → k ≤ 0 := by
  intro k hk
  have hC : LaurentPolynomial.C (-1 : R) = (-1 : LaurentPolynomial R) := by
    rw [map_neg, map_one]
  have hpow : ((-1 : LaurentPolynomial R) ^ N) = LaurentPolynomial.C ((-1 : R) ^ N) := by
    rw [← hC]
    exact (map_pow (LaurentPolynomial.C : R →+* LaurentPolynomial R) (-1) N).symm
  rw [hpow, LaurentPolynomial.C_apply] at hk
  by_cases hk0 : k = 0
  · omega
  · simp [hk0] at hk

/-- Mapping coefficients of a Laurent polynomial along a ring homomorphism does not increase
the exponents of nonzero coefficients. -/
lemma laurentCoeffLE_addMonoidAlgebra_map {H : Type} [Ring H] [Algebra ℂ H]
    {x : LaurentPolynomial ℂ} {a : ℤ} (hx : ∀ k, x.coeff k ≠ 0 → k ≤ a) :
    ∀ k, (AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom x).coeff k ≠ 0 → k ≤ a := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_map] at hk
  have hxne : x.coeff k ≠ 0 := by
    intro h0
    apply hk
    simp [h0]
  exact hx k hxne

/-- Coefficients of a finite product of Laurent monomials are bounded above by the sum of their
exponents. -/
lemma laurentCoeffLE_prod {ι R : Type*} [Fintype ι] [CommSemiring R]
    (c : ι → R) (a : ι → ℤ) :
    ∀ k, (∏ i, (LaurentPolynomial.C (c i) * LaurentPolynomial.T (a i) :
      LaurentPolynomial R)).coeff k ≠ 0 → k ≤ ∑ i, a i := by
  classical
  have hF : ∀ s : Finset ι, ∀ k,
      (∏ i ∈ s, (LaurentPolynomial.C (c i) * LaurentPolynomial.T (a i) :
        LaurentPolynomial R)).coeff k ≠ 0 → k ≤ ∑ i ∈ s, a i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro k hk
        simp only [Finset.prod_empty] at hk
        simp only [Finset.sum_empty]
        rw [LaurentPolynomial.coeff_one] at hk
        by_cases hk0 : k = 0
        · omega
        · simp [hk0] at hk
    | @insert i s hi ih =>
        intro k hk
        rw [Finset.prod_insert hi] at hk
        rw [Finset.sum_insert hi]
        have hmul := laurentCoeffLE_mul
          (f := LaurentPolynomial.C (c i) * LaurentPolynomial.T (a i))
          (g := ∏ j ∈ s, (LaurentPolynomial.C (c j) * LaurentPolynomial.T (a j) :
            LaurentPolynomial R))
          (a := a i) (b := ∑ j ∈ s, a j)
          (laurentCoeffLE_C_mul_T (c i) (a i)) ih k hk
        exact hmul
  intro k hk
  simpa using hF Finset.univ k (by simpa using hk)

/-- Coefficientwise, a normalized bulk coefficient has no larger exponents than its word
evaluations. -/
lemma descendantBulkCoefficient_coeff_le {I : Type*} [LinearOrder I]
    (odd : I → Bool) (m : I →₀ ℕ) (evaluate : List I → LaurentPolynomial ℂ) (M : ℤ)
    (h : ∀ word ∈ m.toMultiset.toList.permutations.toFinset, ∀ k,
      (evaluate word).coeff k ≠ 0 → k ≤ M) :
    ∀ k, (descendantBulkCoefficient odd m evaluate).coeff k ≠ 0 → k ≤ M := by
  classical
  intro k hk
  let f : LaurentPolynomial ℂ →ₗ[ℚ] ℂ :=
    { toFun := fun x => x.coeff k
      map_add' := by intro x y; simp
      map_smul' := by
        intro q x
        simp [AddMonoidAlgebra.coeff_smul] }
  have hmap := descendantBulkCoefficient_map f odd m evaluate
  have hk' : f (descendantBulkCoefficient odd m evaluate) ≠ 0 := hk
  have hfun : (fun word => (evaluate word).coeff k) = (fun word => f (evaluate word)) := by
    funext word
    rfl
  have hscalar : descendantBulkCoefficient odd m (fun word => (evaluate word).coeff k) ≠ 0 := by
    rw [hfun, ← hmap]
    exact hk'
  obtain ⟨word, hword, hne⟩ :=
    exists_evaluate_ne_zero_of_descendantBulkCoefficient_ne_zero odd m
      (fun word => (evaluate word).coeff k) hscalar
  exact h word hword k hne

/-- `polyInvLambdaToLaurent` has no coefficient with a positive exponent. -/
lemma polyInvLambdaToLaurent_coeff_eq_zero_of_pos (p : Polynomial ℂ) {k : ℤ} (hk : 0 < k) :
    (HodgeAtoms.QRR.polyInvLambdaToLaurent p).coeff k = 0 := by
  rw [HodgeAtoms.QRR.polyInvLambdaToLaurent_def]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      rw [hp, hq, add_zero]
  | monomial n a =>
      rw [Polynomial.aeval_monomial, LaurentPolynomial.T_pow]
      rw [LaurentPolynomial.algebraMap_apply]
      have hnk : (-(n : ℤ)) ≠ k := by omega
      rw [LaurentPolynomial.coeff_C_mul_T]
      simp [hnk]

/-- Every Laurent polynomial has a finite upper bound on the exponents of its nonzero
coefficients. -/
lemma exists_coeff_le {R : Type*} [Semiring R] (f : LaurentPolynomial R) :
    ∃ E : ℤ, ∀ k, f.coeff k ≠ 0 → k ≤ E := by
  classical
  by_cases h : f.coeff.support.Nonempty
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image f.coeff.support (fun k => k) h
    refine ⟨m, fun k hk => ?_⟩
    exact hmax k (Finsupp.mem_support_iff.mpr hk)
  · refine ⟨0, fun k hk => ?_⟩
    exact absurd ⟨k, Finsupp.mem_support_iff.mpr hk⟩ h

/-- If the powers of `λ` in the correlators of degree `d` are bounded above uniformly in the number of
insertions, the powers of `λ` in the coefficient of a bulk monomial of the twisted J-function
exceed the total `λ`-power of the monomial by a bounded amount. -/
theorem twistedBigJCoefficient_order_bound {H D I : Type} [Ring H] [Algebra ℂ H] [Zero D]
    [Fintype I] [LinearOrder I] (φ : I → H) (deg : I → ℕ) (φdual : I → H)
    (e : LaurentPolynomial H)
    (corr : ∀ n : ℕ, D → (Fin n → H) → (Fin n → ℕ) → LaurentPolynomial ℂ) (d : D)
    (hcorr : ∃ B : ℤ, ∀ n a b k, (corr n d a b).coeff k ≠ 0 → k ≤ B) :
    ∃ c : ℤ, ∀ (m : (I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) (p k : ℤ),
      (twistedBigJCoefficient φ deg φdual e corr d m p).coeff k ≠ 0 →
        k ≤ m.sum (fun b n => (n : ℤ) * (ofLex (ofLex b).2).2) + c := by
  classical
  obtain ⟨B, hB⟩ := hcorr
  obtain ⟨E, hE⟩ := exists_coeff_le e
  refine ⟨max 0 (B + E), ?_⟩
  intro m p k hk
  let cls : I ×ₗ (ℕ ×ₗ ℤ) → I := fun a => (ofLex a).1
  let pow : I ×ₗ (ℕ ×ₗ ℤ) → ℕ := fun a => (ofLex (ofLex a).2).1
  let lam : I ×ₗ (ℕ ×ₗ ℤ) → ℤ := fun a => (ofLex (ofLex a).2).2
  let odd : I ×ₗ (ℕ ×ₗ ℤ) → Bool := fun a => decide (Odd (deg (cls a)))
  let c : I → ℕ → LaurentPolynomial ℂ := fun i l =>
    descendantBulkCoefficient odd m fun word =>
      let w := word.get
      LaurentPolynomial.C ((-1 : ℂ) ^ (word.map pow).sum) *
        LaurentPolynomial.T (word.map lam).sum *
        corr (word.length + 1) d (Fin.snoc (fun j => φ (cls (w j))) (φ i))
          (Fin.snoc (fun j => pow (w j)) l)
  let M : ℤ := m.sum (fun b n => (n : ℤ) * lam b)
  let term2 : I ×ₗ (ℕ ×ₗ ℤ) → LaurentPolynomial H := fun a =>
    if d = 0 ∧ m = Finsupp.single a 1 ∧ p = (pow a : ℤ) then
      LaurentPolynomial.C (φ (cls a)) * LaurentPolynomial.T (lam a) else 0
  let t1 : LaurentPolynomial H := if d = 0 ∧ m = 0 ∧ p = 1 then 1 else 0
  let t2 : LaurentPolynomial H := ∑ a ∈ m.support, term2 a
  let summand : I → LaurentPolynomial H := fun i =>
    (-1 : LaurentPolynomial H) ^ ((m.toMultiset.countP fun a => odd a = true) * deg i) *
      (LaurentPolynomial.C (φdual i) * e *
        AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom (c i (-p - 1).toNat))
  let t3 : LaurentPolynomial H :=
    if (d = 0 ∧ m.degree ≤ 1) ∨ 0 ≤ p then 0 else ∑ i : I, summand i
  have hdec : twistedBigJCoefficient φ deg φdual e corr d m p = t1 + t2 + t3 := by
    rw [twistedBigJCoefficient_eq]
  rw [hdec] at hk
  have hsum : t1.coeff k + t2.coeff k + t3.coeff k ≠ 0 := by
    simpa only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] using hk
  have hbound1 : t1.coeff k ≠ 0 → k ≤ M := by
    intro ht
    have hcond : d = 0 ∧ m = 0 ∧ p = 1 := by
      by_contra hc
      have h0 : t1 = 0 := by simp [t1, hc]
      rw [h0] at ht
      simp at ht
    obtain ⟨hd, hm, hp⟩ := hcond
    subst m
    have hk0 : k = 0 := by
      have h1 : t1 = 1 := by simp [t1, hd, hp]
      rw [h1, LaurentPolynomial.coeff_one] at ht
      by_cases hk0 : k = 0
      · exact hk0
      · simp [hk0] at ht
    have hM : M = 0 := by simp [M]
    omega
  have hbound2 : t2.coeff k ≠ 0 → k ≤ M := by
    intro ht
    have hcoeffsum : (∑ a ∈ m.support, (term2 a).coeff k) ≠ 0 := by
      have ht' : t2.coeff k ≠ 0 := ht
      simpa only [t2, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] using ht'
    obtain ⟨a, ha, haterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeffsum
    have hcond : d = 0 ∧ m = Finsupp.single a 1 ∧ p = (pow a : ℤ) := by
      by_contra hc
      have h0 : term2 a = 0 := by simp [term2, hc]
      rw [h0] at haterm
      simp at haterm
    obtain ⟨hd, hm, hp⟩ := hcond
    have hterm' : (LaurentPolynomial.C (φ (cls a)) * LaurentPolynomial.T (lam a) :
        LaurentPolynomial H).coeff k ≠ 0 := by
      have hteq : term2 a = LaurentPolynomial.C (φ (cls a)) * LaurentPolynomial.T (lam a) := by
        simp [term2, hd, hm, hp]
      rwa [hteq] at haterm
    have hka : k ≤ lam a := laurentCoeffLE_C_mul_T _ _ k hterm'
    have hM : M = lam a := by
      simp only [M]
      rw [hm, Finsupp.sum_single_index (by simp : (fun b n => (n : ℤ) * lam b) a 0 = 0)]
      simp
    rw [hM]
    exact hka
  have hbound3 : t3.coeff k ≠ 0 → k ≤ M + (B + E) := by
    intro ht
    have hcond : ¬ ((d = 0 ∧ m.degree ≤ 1) ∨ 0 ≤ p) := by
      by_contra hc
      have h0 : t3 = 0 := by simp [t3, hc]
      rw [h0] at ht
      simp at ht
    have ht3 : (∑ i : I, summand i).coeff k ≠ 0 := by
      simpa [t3, hcond] using ht
    have hcoeffsum3 : (∑ i : I, (summand i).coeff k) ≠ 0 := by
      simpa only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] using ht3
    obtain ⟨i, hi, himem⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeffsum3
    have hc_bound : ∀ l : ℕ, ∀ j, (c i l).coeff j ≠ 0 → j ≤ M + B := by
      intro l j hj
      refine descendantBulkCoefficient_coeff_le odd m
        (fun word =>
          let w := word.get
          LaurentPolynomial.C ((-1 : ℂ) ^ (word.map pow).sum) *
            LaurentPolynomial.T (word.map lam).sum *
            corr (word.length + 1) d
              (Fin.snoc (fun j => φ (cls (w j))) (φ i))
              (Fin.snoc (fun j => pow (w j)) l))
        (M + B) ?_ j ?_
      · intro word hword k' hk'
        have hperm := List.mem_permutations.mp (List.mem_toFinset.mp hword)
        have hmulti : ((word : Multiset (I ×ₗ (ℕ ×ₗ ℤ))) = Finsupp.toMultiset m) := by
          rw [Multiset.coe_eq_coe.mpr hperm, Multiset.coe_toList]
        have hword_sum : (word.map lam).sum = M := by
          simpa [M] using HodgeAtoms.sum_map_of_toMultiset_eq_int word m lam hmulti
        dsimp only at hk'
        have h1 : ∀ j, (LaurentPolynomial.C ((-1 : ℂ) ^ (word.map pow).sum) *
            LaurentPolynomial.T ((word.map lam).sum) : LaurentPolynomial ℂ).coeff j ≠ 0 →
            j ≤ (word.map lam).sum :=
          laurentCoeffLE_C_mul_T _ _
        have h2 : ∀ j, (corr (word.length + 1) d
              (Fin.snoc (fun j => φ (cls (word.get j))) (φ i))
              (Fin.snoc (fun j => pow (word.get j)) l)).coeff j ≠ 0 → j ≤ B :=
          fun j hj => hB _ _ _ j hj
        have hmul := laurentCoeffLE_mul h1 h2 k' hk'
        omega
      · simpa [c] using hj
    have hmap_bound : ∀ j,
        (AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom
          (c i (-p - 1).toNat)).coeff j ≠ 0 → j ≤ M + B :=
      laurentCoeffLE_addMonoidAlgebra_map (x := c i (-p - 1).toNat) (a := M + B)
        (hc_bound (-p - 1).toNat)
    have hprod1 : ∀ j,
        ((LaurentPolynomial.C (φdual i) * e : LaurentPolynomial H)).coeff j ≠ 0 → j ≤ E := by
      intro j hj
      have h := laurentCoeffLE_mul
        (f := LaurentPolynomial.C (φdual i)) (g := e) (a := 0) (b := E)
        (laurentCoeffLE_C (φdual i)) (fun k hk => hE k hk) j hj
      simpa using h
    have hprod2 : ∀ j,
        ((LaurentPolynomial.C (φdual i) * e *
          AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom
            (c i (-p - 1).toNat))).coeff j ≠ 0 → j ≤ E + (M + B) := by
      intro j hj
      exact laurentCoeffLE_mul hprod1 hmap_bound j hj
    have hsign : ∀ j,
        ((-1 : LaurentPolynomial H) ^
          ((m.toMultiset.countP fun a => odd a = true) * deg i)).coeff j ≠ 0 → j ≤ 0 :=
      laurentCoeffLE_neg_one_pow _
    have himem_bound : (summand i).coeff k ≠ 0 → k ≤ (M + B) + E := by
      intro hs
      have h := laurentCoeffLE_mul hsign hprod2 k hs
      omega
    have h := himem_bound himem
    omega
  by_cases h1 : t1.coeff k ≠ 0
  · have hb := hbound1 h1
    have hc0 : 0 ≤ max 0 (B + E) := le_max_left _ _
    change k ≤ M + max 0 (B + E)
    omega
  · by_cases h2 : t2.coeff k ≠ 0
    · have hb := hbound2 h2
      have hc0 : 0 ≤ max 0 (B + E) := le_max_left _ _
      change k ≤ M + max 0 (B + E)
      omega
    · have h3 : t3.coeff k ≠ 0 := by
        intro h30
        apply hsum
        rw [not_not.mp h1, not_not.mp h2, h30]
        simp
      have hb := hbound3 h3
      have hle : B + E ≤ max 0 (B + E) := le_max_right _ _
      change k ≤ M + max 0 (B + E)
      omega

/-- The powers of `λ` in the inverse-Euler twisted correlators of a numerical class are bounded above,
uniformly in the number of insertions and the powers of the cotangent classes. -/
theorem eulerNormalizationTwistedCorrelator_order_bound (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (d : effectiveNumericalCurveClasses F.over.hom) :
    ∃ B : ℤ, ∀ (n : ℕ) (a : Fin n → CohomologyRing F) (b : Fin n → ℕ) (k : ℤ),
      (eulerNormalizationTwistedCorrelator F hW V n d a b).coeff k ≠ 0 → k ≤ B := by
  classical
  refine ⟨∑ α : W,
    (-(bundleRank F (V α) : ℤ) - bundleFirstChernDegree F (V α) d), ?_⟩
  intro n a b k hk
  rw [eulerNormalizationTwistedCorrelator_def] at hk
  have hsum : (∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
      (eulerTwistedCorrelatorFixedClass F hW V n β a b).coeff k) ≠ 0 := by
    simpa only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] using hk
  obtain ⟨β, hβmem, hβk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hβ : β ∈ representedStableMapHomologyClasses F.over d :=
    (representedStableMapHomologyClasses_finite F d).mem_toFinset.mp hβmem
  rw [eulerTwistedCorrelatorFixedClass_def] at hβk
  have hF1 : ∀ j,
      (∏ α : W, equivariantEulerFactor α (-(stableMapIndexVirtualRank F n β (V α)))).coeff j ≠ 0 →
        j ≤ ∑ α : W, (-(stableMapIndexVirtualRank F n β (V α))) := by
    intro j hj
    have hEq : (∏ α : W, equivariantEulerFactor α (-(stableMapIndexVirtualRank F n β (V α)))) =
        ∏ α : W,
          (LaurentPolynomial.C (((α : ℤ) : ℂ) ^
              (-(stableMapIndexVirtualRank F n β (V α)))) *
            LaurentPolynomial.T (-(stableMapIndexVirtualRank F n β (V α)))) := by
      refine Finset.prod_congr rfl fun α _ => ?_
      rw [equivariantEulerFactor_def]
    rw [hEq] at hj
    exact laurentCoeffLE_prod _ _ j hj
  have hF2 : ∀ j,
      (HodgeAtoms.QRR.polyInvLambdaToLaurent
        ((qrrTwistedCorrelator F W hW V n b).1 β a)).coeff j ≠ 0 → j ≤ 0 := by
    intro j hj
    by_contra hle
    exact hj (polyInvLambdaToLaurent_coeff_eq_zero_of_pos _ (by omega))
  have hbound := laurentCoeffLE_mul hF1 hF2 k hβk
  rw [add_zero] at hbound
  have hsumrank : (∑ α : W, (-(stableMapIndexVirtualRank F n β (V α)))) =
      ∑ α : W, (-(bundleRank F (V α) : ℤ) - bundleFirstChernDegree F (V α) d) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [stableMapIndexVirtualRank_eq_bundleRank_add_bundleFirstChernDegree F n β (V α) d hβ]
    ring
  rw [hsumrank] at hbound
  exact hbound

end HodgeAtoms
