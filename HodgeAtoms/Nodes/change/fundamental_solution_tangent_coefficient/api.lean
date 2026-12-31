module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fundamental_solution_polynomial_coefficient
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Sort
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
import all HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.monotone.api

@[expose] public noncomputable section

namespace HodgeAtoms


/-- At a given numerical degree and bulk monomial only finitely many input
polynomials contribute. Their largest exponent bounds this Laurent series. -/
@[blueprint "fundamental_solution_tangent_coefficient_bounded"]
theorem fundamentalSolutionTangentCoefficient_bounded {A H D J I : Type*}
    [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [AddMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (bulkOdd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (basis : I → H) (basisOdd : I → Bool)
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ A)) (d : D) (m : J →₀ ℕ) :
    ∃ N : ℤ, ∀ i > N, fundamentalSolutionTangentCoefficient pairing bulk bulkOdd
      correlator basis basisOdd p d m i = 0 := by
  classical
  let top (u : D × D) (v : (J →₀ ℕ) × (J →₀ ℕ)) := (p u.1 v.1).support.sup Prod.snd
  let bound := (Finset.antidiagonal d).sup fun u => (Finset.antidiagonal m).sup (top u)
  refine ⟨bound, ?_⟩
  intro i hi
  unfold fundamentalSolutionTangentCoefficient
  split
  · apply Finset.sum_eq_zero
    intro u hu
    apply Finset.sum_eq_zero
    intro v hv
    have zero := fundamentalSolutionPolynomialCoefficient_above pairing bulk bulkOdd correlator
      basis basisOdd (p u.1 v.1) u.2 v.2 i (by
        intro a ha
        have h₀ : a.2 ≤ top u v := Finset.le_sup ha
        have h₁ : top u v ≤ (Finset.antidiagonal m).sup (top u) := Finset.le_sup hv
        have h₂ : (Finset.antidiagonal m).sup (top u) ≤ bound :=
          Finset.le_sup (f := fun u => (Finset.antidiagonal m).sup (top u)) hu
        have : a.2 ≤ bound := h₀.trans (h₁.trans h₂)
        omega)
    simp only [zero, smul_zero]
  · rfl

/-- At zero numerical degree and zero bulk monomial, if `0` splits only as `0 + 0`, the tangent
coefficient of `M(θ)p` recovers the degree-`i` polynomial coefficient of `p 0 0`. -/
theorem fundamentalSolutionTangentCoefficient_zero_zero {A H D J I : Type*}
    [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [AddMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (bulkOdd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (basis : I → H) (basisOdd : I → Bool)
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ A))
    (hanti0 : Finset.antidiagonal (0 : D) = {(0, 0)}) (i : ℤ) :
    fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis basisOdd p 0 0 i =
      (p 0 0).sum fun term c => if (term.2 : ℤ) = i then c • basis term.1 else 0 := by
  classical
  unfold fundamentalSolutionTangentCoefficient
  have hodd : ∀ j : J, bulkOdd j = true → (0 : J →₀ ℕ) j ≤ 1 := by
    intro j _
    simp
  split_ifs
  rw [hanti0]
  have hm0 : Finset.antidiagonal (0 : J →₀ ℕ) = {(0, 0)} := by
    ext ⟨a, b⟩
    simp
  rw [hm0]
  simp only [Finset.sum_singleton, Finsupp.toMultiset_zero]
  have hsort : (0 : Multiset J).sort (fun a b => a ≤ b) = [] := by
    simp
  rw [hsort, List.append_nil]
  have hsign : bulkKoszulSign (fun j => if bulkOdd j then 1 else 0)
      (([] : List J).get) = (1 : ℤ) := by
    unfold bulkKoszulSign
    simp
  rw [hsign, one_zsmul]
  unfold fundamentalSolutionPolynomialCoefficient
  refine Finset.sum_congr rfl fun term _ => ?_
  by_cases hle : i ≤ (term.2 : ℤ)
  · simp only [hle, ↓reduceIte]
    by_cases heq : (term.2 : ℤ) = i
    · simp only [heq, ↓reduceIte, sub_self, Int.toNat_zero]
      simp [genusZeroFundamentalSolution]
    · simp only [heq, ↓reduceIte]
      have hpos : 0 < ((term.2 : ℤ) - i).toNat := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      rw [hk]
      simp [genusZeroFundamentalSolution]
  · have hne : (term.2 : ℤ) ≠ i := by omega
    simp only [hle, hne, ↓reduceIte]

/-- When the bulk monomial is odd-squarefree for `bulkOdd`, the tangent coefficient is the
signed antidiagonal sum of polynomial coefficients. -/
theorem fundamentalSolutionTangentCoefficient_eq_sum {A H D J I : Type*}
    [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [AddMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (bulkOdd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (basis : I → H) (basisOdd : I → Bool)
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ A)) (d : D) (m : J →₀ ℕ) (i : ℤ)
    (hodd : ∀ j, bulkOdd j = true → m j ≤ 1) :
    fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis basisOdd
        p d m i =
      ∑ degrees ∈ Finset.antidiagonal d, ∑ powers ∈ Finset.antidiagonal m,
        let word := powers.1.toMultiset.sort ++ powers.2.toMultiset.sort
        let sign := bulkKoszulSign (fun j => if bulkOdd j then 1 else 0) word.get
        sign • fundamentalSolutionPolynomialCoefficient pairing bulk bulkOdd correlator
          basis basisOdd (p degrees.1 powers.1) degrees.2 powers.2 i := by
  classical
  unfold fundamentalSolutionTangentCoefficient
  rw [dif_pos hodd]

/-- When the bulk monomial repeats an odd coordinate, the tangent coefficient is zero. -/
theorem fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree {A H D J I : Type*}
    [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [AddMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (bulkOdd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (basis : I → H) (basisOdd : I → Bool)
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ A)) (d : D) (m : J →₀ ℕ) (i : ℤ)
    (hodd : ¬ ∀ j, bulkOdd j = true → m j ≤ 1) :
    fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis basisOdd
        p d m i = 0 := by
  classical
  unfold fundamentalSolutionTangentCoefficient
  rw [dif_neg hodd]

/-- The tangent coefficient of a single input monomial `X^k` at `(idx, 0)` supported
at the origin degree and bulk monomial: a Koszul sign for the sorted bulk word times
the polynomial coefficient, which is `X^k` times the fundamental-solution coefficient
at nonnegative inverse-loop powers and zero at positive powers. -/
theorem fundamentalSolutionTangentCoefficient_single {R₀ H D J I : Type*}
    [CommRing R₀] [Algebra ℚ (Polynomial R₀)] [AddCommGroup H] [Module (Polynomial R₀) H]
    [AddMonoid D] [DecidableEq D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[Polynomial R₀] Module.Dual (Polynomial R₀) H) (bulk : J → H) (bulkOdd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual (Polynomial R₀) H)
    (basis : I → H) (basisOdd : I → Bool)
    (idx : I) (k : ℕ) (d : D) (m : J →₀ ℕ) (t : ℤ)
    (hodd : ∀ j, bulkOdd j = true → m j ≤ 1) :
    fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis basisOdd
        (fun d' m' => if d' = 0 ∧ m' = 0 then Finsupp.single (idx, 0) ((Polynomial.X : Polynomial R₀) ^ k)
          else 0) d m t =
      (bulkKoszulSign (fun j => if bulkOdd j then 1 else 0) ((m.toMultiset.sort).get)) •
        (if t ≤ 0 then ((Polynomial.X : Polynomial R₀) ^ k) •
          genusZeroFundamentalSolution pairing bulk bulkOdd correlator (basis idx)
            (basisOdd idx) d m ((0 : ℤ) - t).toNat else 0) := by
  classical
  rw [fundamentalSolutionTangentCoefficient_eq_sum pairing bulk bulkOdd correlator basis
    basisOdd _ d m t hodd]
  rw [Finset.sum_eq_single (0, d)]
  · rw [Finset.sum_eq_single (0, m)]
    · dsimp only
      rw [ite_eq_left (show (0 : D) = 0 ∧ (0 : J →₀ ℕ) = 0 from ⟨rfl, rfl⟩),
        show (0 : J →₀ ℕ).toMultiset.sort (· ≤ ·) = [] by simp, List.nil_append]
      congr 1
      unfold fundamentalSolutionPolynomialCoefficient
      rw [Finsupp.sum_single_index]
      · by_cases ht : t ≤ 0 <;> simp [ht]
      · by_cases ht : t ≤ 0 <;> simp [ht]
    · intro powers hpowers hne
      by_cases h1 : powers.1 = 0
      · exfalso
        apply hne
        rw [Prod.ext_iff]
        have hsum := Finset.mem_antidiagonal.mp hpowers
        exact ⟨h1, by rw [h1, zero_add] at hsum; exact hsum⟩
      · dsimp only
        rw [ite_eq_right (by rintro ⟨-, h2⟩; exact h1 h2 : ¬ ((0 : D) = 0 ∧ powers.1 = 0))]
        unfold fundamentalSolutionPolynomialCoefficient
        simp
    · intro hmem
      exfalso
      exact hmem (by rw [Finset.mem_antidiagonal]; simp)
  · intro degrees hdegrees hne
    by_cases h1 : degrees.1 = 0
    · exfalso
      apply hne
      rw [Prod.ext_iff]
      have hsum := Finset.mem_antidiagonal.mp hdegrees
      exact ⟨h1, by rw [h1, zero_add] at hsum; exact hsum⟩
    · apply Finset.sum_eq_zero
      intro powers _
      dsimp only
      rw [ite_eq_right (by rintro ⟨h2, -⟩; exact h1 h2 : ¬ (degrees.1 = 0 ∧ powers.1 = 0))]
      unfold fundamentalSolutionPolynomialCoefficient
      simp
  · intro hmem
    exfalso
    exact hmem (by rw [Finset.mem_antidiagonal]; simp)

/-- One term of the linearity expansion: a polynomial coefficient times a
fundamental-solution coefficient is the sum over its polynomial coefficients
of the shifted single-monomial tangent coefficients. -/
theorem fundamentalSolutionTangentCoefficient_expand_term {R₀ H D J I : Type*}
    [CommRing R₀] [Algebra ℚ (Polynomial R₀)] [AddCommGroup H] [Module (Polynomial R₀) H]
    [AddMonoid D] [DecidableEq D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[Polynomial R₀] Module.Dual (Polynomial R₀) H) (bulk : J → H)
    (bulkOdd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual (Polynomial R₀) H)
    (basis : I → H) (basisOdd : I → Bool)
    (term : I × ℕ) (c : Polynomial R₀) (d : D) (m : J →₀ ℕ) (t : ℤ)
    (hodd : ∀ j, bulkOdd j = true → m j ≤ 1) :
    (if t ≤ (term.2 : ℤ) then c •
          genusZeroFundamentalSolution pairing bulk bulkOdd correlator (basis term.1)
            (basisOdd term.1) d m ((term.2 : ℤ) - t).toNat else 0) =
        ∑ k ∈ c.support, Polynomial.C (c.coeff k) •
          fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis basisOdd
            (fun d' m' => if d' = 0 ∧ m' = 0 then
              Finsupp.single (term.1, 0) ((Polynomial.X : Polynomial R₀) ^ k) else 0)
            d m (t - (term.2 : ℤ)) := by
    calc (if t ≤ (term.2 : ℤ) then c •
            genusZeroFundamentalSolution pairing bulk bulkOdd correlator (basis term.1)
              (basisOdd term.1) d m ((term.2 : ℤ) - t).toNat else 0)
        = ∑ k ∈ c.support, Polynomial.C (c.coeff k) • ((1 : ℤ) •
            (if t - (term.2 : ℤ) ≤ 0 then ((Polynomial.X : Polynomial R₀) ^ k) •
              genusZeroFundamentalSolution pairing bulk bulkOdd correlator (basis term.1)
                (basisOdd term.1) d m
                (((0 : ℤ) - (t - (term.2 : ℤ))).toNat) else 0)) := by
          by_cases ht : t ≤ (term.2 : ℤ)
          · rw [ite_eq_left ht]
            have hper : ∀ k : ℕ, Polynomial.C (c.coeff k) • ((1 : ℤ) •
                  (if t - (term.2 : ℤ) ≤ 0 then ((Polynomial.X : Polynomial R₀) ^ k) •
                    genusZeroFundamentalSolution pairing bulk bulkOdd correlator
                      (basis term.1) (basisOdd term.1) d m
                      (((0 : ℤ) - (t - (term.2 : ℤ))).toNat) else 0)) =
                Polynomial.C (c.coeff k) • (((Polynomial.X : Polynomial R₀) ^ k) •
                  genusZeroFundamentalSolution pairing bulk bulkOdd correlator
                    (basis term.1) (basisOdd term.1) d m
                    ((term.2 : ℤ) - t).toNat) := by
              intro k
              rw [ite_eq_left (by omega : t - (term.2 : ℤ) ≤ 0),
                show ((0 : ℤ) - (t - (term.2 : ℤ))) = (term.2 : ℤ) - t by ring, one_zsmul]
            rw [Finset.sum_congr rfl (fun k _ => hper k)]
            conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow c]
            rw [Finset.sum_smul]
            apply Finset.sum_congr rfl
            intro k _
            rw [← smul_smul]
          · rw [ite_eq_right ht]
            symm
            apply Finset.sum_eq_zero
            intro k _
            rw [ite_eq_right (by omega : ¬ t - (term.2 : ℤ) ≤ 0)]
            simp
      _ = ∑ k ∈ c.support, Polynomial.C (c.coeff k) •
            fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis
              basisOdd
              (fun d' m' => if d' = 0 ∧ m' = 0 then
                Finsupp.single (term.1, 0) ((Polynomial.X : Polynomial R₀) ^ k) else 0)
              d m (t - (term.2 : ℤ)) := by
          apply Finset.sum_congr rfl
          intro k _
          congr 1
          rw [fundamentalSolutionTangentCoefficient_single pairing bulk bulkOdd correlator
            basis basisOdd term.1 k d m (t - (term.2 : ℤ)) hodd,
            bulkKoszulSign_of_monotone (fun j => if bulkOdd j then 1 else 0)
              ((m.toMultiset.sort (fun a b => a ≤ b)).get) (by
                intro a b hab
                exact (List.pairwise_iff_get.mp
                  (Multiset.pairwise_sort m.toMultiset (fun a b => a ≤ b))) a b hab)]

/-- The polynomial coefficient at a split, expanded over its terms and their
polynomial coefficients as shifted single-monomial tangent coefficients. -/
theorem fundamentalSolutionTangentCoefficient_expand_polyCoeff {R₀ H D J I : Type*}
    [CommRing R₀] [Algebra ℚ (Polynomial R₀)] [AddCommGroup H] [Module (Polynomial R₀) H]
    [AddMonoid D] [DecidableEq D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[Polynomial R₀] Module.Dual (Polynomial R₀) H) (bulk : J → H)
    (bulkOdd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual (Polynomial R₀) H)
    (basis : I → H) (basisOdd : I → Bool)
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial R₀)) (d' d'' : D)
    (powers : (J →₀ ℕ) × (J →₀ ℕ)) (m : J →₀ ℕ) (t : ℤ)
    (hpowers : powers ∈ Finset.antidiagonal m)
    (hodd : ∀ j, bulkOdd j = true → m j ≤ 1) :
    fundamentalSolutionPolynomialCoefficient pairing bulk bulkOdd correlator basis basisOdd
        (p d' powers.1) d'' powers.2 t =
      ∑ term ∈ (p d' powers.1).support,
        ∑ k ∈ (p d' powers.1 term).support,
          (Polynomial.C ((p d' powers.1 term).coeff k)) •
            fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis
              basisOdd
              (fun d' m' => if d' = 0 ∧ m' = 0 then
                Finsupp.single (term.1, 0) ((Polynomial.X : Polynomial R₀) ^ k) else 0)
              d'' powers.2 (t - (term.2 : ℤ)) := by
  have hodd2 : ∀ j, bulkOdd j = true → powers.2 j ≤ 1 := by
    intro j hj
    have hle : powers.2 j ≤ m j := by
      have happ := Finsupp.add_apply powers.1 powers.2 j
      rw [Finset.mem_antidiagonal.mp hpowers] at happ
      omega
    exact le_trans hle (hodd j hj)
  show (p d' powers.1).sum (fun term c => if t ≤ (term.2 : ℤ) then c •
      genusZeroFundamentalSolution pairing bulk bulkOdd correlator (basis term.1)
        (basisOdd term.1) d'' powers.2 ((term.2 : ℤ) - t).toNat else 0) = _
  apply Finset.sum_congr rfl
  intro term _
  exact fundamentalSolutionTangentCoefficient_expand_term pairing bulk bulkOdd correlator
    basis basisOdd term (p d' powers.1 term) d'' powers.2 t hodd2

/-- One splitting term of the linearity expansion: the signed polynomial
coefficient at a split is the signed sum over its terms and their polynomial
coefficients of the shifted single-monomial tangent coefficients. -/
theorem fundamentalSolutionTangentCoefficient_expand_split {R₀ H D J I : Type*}
    [CommRing R₀] [Algebra ℚ (Polynomial R₀)] [AddCommGroup H] [Module (Polynomial R₀) H]
    [AddMonoid D] [DecidableEq D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[Polynomial R₀] Module.Dual (Polynomial R₀) H) (bulk : J → H)
    (bulkOdd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual (Polynomial R₀) H)
    (basis : I → H) (basisOdd : I → Bool)
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial R₀)) (d' d'' : D)
    (powers : (J →₀ ℕ) × (J →₀ ℕ)) (m : J →₀ ℕ) (t : ℤ)
    (hpowers : powers ∈ Finset.antidiagonal m)
    (hodd : ∀ j, bulkOdd j = true → m j ≤ 1) :
    bulkKoszulSign (fun j => if bulkOdd j then 1 else 0)
        ((powers.1.toMultiset.sort ++ powers.2.toMultiset.sort).get) •
      fundamentalSolutionPolynomialCoefficient pairing bulk bulkOdd correlator basis basisOdd
        (p d' powers.1) d'' powers.2 t =
    bulkKoszulSign (fun j => if bulkOdd j then 1 else 0)
        ((powers.1.toMultiset.sort ++ powers.2.toMultiset.sort).get) •
      ∑ term ∈ (p d' powers.1).support,
        ∑ k ∈ (p d' powers.1 term).support,
          (Polynomial.C ((p d' powers.1 term).coeff k)) •
            fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis
              basisOdd
              (fun d' m' => if d' = 0 ∧ m' = 0 then
                Finsupp.single (term.1, 0) ((Polynomial.X : Polynomial R₀) ^ k) else 0)
              d'' powers.2 (t - (term.2 : ℤ)) :=
  congrArg _ (fundamentalSolutionTangentCoefficient_expand_polyCoeff pairing bulk bulkOdd
    correlator basis basisOdd p d' d'' powers m t hpowers hodd)

/-- Linearity of the tangent coefficient in the polynomial input, at a
squarefree bulk monomial: the coefficient of `M(θ)p` is the signed sum over
degree and monomial splittings and over the terms and polynomial coefficients
of the input, of the shifted single-monomial coefficients. -/
theorem fundamentalSolutionTangentCoefficient_expand {R₀ H D J I : Type*}
    [CommRing R₀] [Algebra ℚ (Polynomial R₀)] [AddCommGroup H] [Module (Polynomial R₀) H]
    [AddMonoid D] [DecidableEq D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[Polynomial R₀] Module.Dual (Polynomial R₀) H) (bulk : J → H)
    (bulkOdd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual (Polynomial R₀) H)
    (basis : I → H) (basisOdd : I → Bool)
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial R₀)) (d : D) (m : J →₀ ℕ) (t : ℤ)
    (hodd : ∀ j, bulkOdd j = true → m j ≤ 1) :
    fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis basisOdd
        p d m t =
      ∑ degrees ∈ Finset.antidiagonal d, ∑ powers ∈ Finset.antidiagonal m,
        bulkKoszulSign (fun j => if bulkOdd j then 1 else 0)
            ((powers.1.toMultiset.sort ++ powers.2.toMultiset.sort).get) •
          ∑ term ∈ (p degrees.1 powers.1).support,
            ∑ k ∈ (p degrees.1 powers.1 term).support,
              (Polynomial.C ((p degrees.1 powers.1 term).coeff k)) •
                fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis
                  basisOdd
                  (fun d' m' => if d' = 0 ∧ m' = 0 then
                    Finsupp.single (term.1, 0) ((Polynomial.X : Polynomial R₀) ^ k) else 0)
                  degrees.2 powers.2 (t - (term.2 : ℤ)) := by
  classical
  rw [fundamentalSolutionTangentCoefficient_eq_sum pairing bulk bulkOdd correlator basis
    basisOdd p d m t hodd]
  apply Finset.sum_congr rfl
  intro degrees hdegrees
  apply Finset.sum_congr rfl
  intro powers hpowers
  exact fundamentalSolutionTangentCoefficient_expand_split pairing bulk bulkOdd correlator
    basis basisOdd p degrees.1 degrees.2 powers m t hpowers hodd

end HodgeAtoms
