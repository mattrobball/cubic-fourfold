module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.insert
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api

public section

namespace HodgeAtoms

/-- The left bulk derivative of the fundamental solution at the unit, at bulk
monomial `m + e_a` and inverse-loop power `j + 1`, is the fundamental solution
at the single bulk insertion `bulk a` at `m` and power `j`, for correlators
satisfying the string equation, the degree-zero unit insertion, the unstable
two-point vanishing and graded neighbour symmetry of bulk insertions. -/
@[blueprint "master_fourier_dressed_series_bulk_derivative_algebra"]
theorem genusZeroFundamentalSolution_bulk_derivative
    {A H D J : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [Zero D] [DecidableEq D] [LinearOrder J]
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (odd : J → Bool)
    (cor : D → ℕ → List H → Module.Dual A H) (one : H)
    (hS1 : ∀ (d : D) (k : ℕ) (x : H) (w : List H),
      cor d (k + 1) (one :: x :: w) = cor d k (x :: w))
    (hS0 : ∀ (d : D) (x : H) (w : List H),
      cor d 0 (one :: x :: w) = if d = 0 ∧ w = [] then pairing x else 0)
    (hS2 : ∀ (k : ℕ) (x : H), cor 0 k [x] = 0)
    (hP : ∀ (d : D) (k : ℕ) (pre : List H) (l₁ : List J) (x y : J) (l₂ : List J),
      cor d k (pre ++ (l₁ ++ x :: y :: l₂).map bulk) =
        ((-1 : A) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
          cor d k (pre ++ (l₁ ++ y :: x :: l₂).map bulk))
    (a : J) (d : D) (m : J →₀ ℕ) (j : ℕ) :
    ((fourierLeftBulkCoefficient (fun c => if odd c then (1 : ℤ) else 0) a m : ℤ) : A) •
        genusZeroFundamentalSolution pairing bulk odd cor one false d
          (m + Finsupp.single a 1) (j + 1) =
      genusZeroFundamentalSolution pairing bulk odd cor (bulk a) (odd a) d m j := by
  classical
  -- Scalar conversions between the rational and `A` module structures.
  have hsign : ∀ (n : ℕ) (x : Module.Dual A H),
      ((-1 : ℚ) ^ n) • x = ((-1 : A) ^ n) • x := by
    intro n x
    rcases Nat.even_or_odd n with hn | hn
    · rw [show ((-1 : ℚ) ^ n) = 1 from hn.neg_one_pow,
        show ((-1 : A) ^ n) = 1 from hn.neg_one_pow, one_smul, one_smul]
    · rw [hn.neg_one_pow, hn.neg_one_pow]
      apply LinearMap.ext
      intro y
      simp only [LinearMap.smul_apply]
      rw [neg_one_smul, neg_one_smul]
  have hint : ∀ (n : ℤ) (x : Module.Dual A H),
      ((n : ℚ)) • x = ((n : A)) • x := by
    intro n x
    exact (Int.cast_smul_eq_zsmul ℚ n x).trans (Int.cast_smul_eq_zsmul A n x).symm
  have hmsne : m + Finsupp.single a (1 : ℕ) ≠ 0 := by
    intro h
    have h2 : (m + Finsupp.single a (1 : ℕ)) a = 0 := by
      rw [h]
      simp
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h2
    omega
  -- The bulk coefficient at the zero monomial is evaluation at the empty word.
  have hDBC0 : ∀ e : List J → Module.Dual A H,
      descendantBulkCoefficient odd 0 e = e [] := by
    intro e
    simp [descendantBulkCoefficient]
  have hcount : m.toMultiset.toList.countP odd =
      m.toMultiset.countP (fun j => odd j = true) := by
    calc m.toMultiset.toList.countP odd
        = (m.toMultiset.toList : Multiset J).countP (fun j => odd j = true) := by
          rw [Multiset.coe_countP]
          apply List.countP_congr
          intro x _
          cases odd x <;> simp
      _ = m.toMultiset.countP (fun j => odd j = true) := by
          rw [Multiset.coe_toList]
  -- Graded symmetry of the evaluation with the unit put first.
  have hsym : ∀ (k : ℕ) (l₁ : List J) (x y : J) (l₂ : List J),
      (fun w => cor d k (one :: w.map bulk)) (l₁ ++ x :: y :: l₂) =
        ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
          (fun w => cor d k (one :: w.map bulk)) (l₁ ++ y :: x :: l₂) := by
    intro k l₁ x y l₂
    show cor d k (one :: (l₁ ++ x :: y :: l₂).map bulk) = _
    rw [hsign]
    congr 1
    have h := hP d k [one] l₁ x y l₂
    simpa using h
  -- The inserted bulk coefficient, converted to `A` scalars.
  have hinsA : ∀ k : ℕ,
      ((fourierLeftBulkCoefficient (fun c => if odd c then (1 : ℤ) else 0) a m : ℤ) : A) •
          descendantBulkCoefficient odd (m + Finsupp.single a 1)
            (fun w => cor d k (one :: w.map bulk)) =
        ((-1 : A) ^ (if odd a then m.toMultiset.toList.countP odd else 0)) •
          descendantBulkCoefficient odd m
            (fun w => cor d k (one :: bulk a :: w.map bulk)) := by
    intro k
    have h := fourierLeft_insert_descendantBulkCoefficient odd
      (fun w => cor d k (one :: w.map bulk)) (hsym k) a m
    rw [← hint, h, hsign]
    congr 2
    by_cases ha : odd a = true
    · simp [ha, hcount]
    · have hne : ¬ (odd a = true) := ha
      simp [hne, ha]
  cases j with
  | zero =>
    rw [genusZeroFundamentalSolution_succ, genusZeroFundamentalSolution_zero]
    rw [if_neg (by simp [hmsne] : ¬ (d = 0 ∧ m + Finsupp.single a (1 : ℕ) = 0))]
    simp only [Bool.false_eq_true, ite_false, pow_zero, one_smul]
    rw [← map_smul, hinsA 0]
    by_cases hdm : d = 0 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hdm
      rw [if_pos (show (0 : D) = 0 ∧ (0 : J →₀ ℕ) = 0 from ⟨rfl, rfl⟩), hDBC0]
      simp only [List.map_nil, hS0]
      simp
    · rw [if_neg hdm]
      have hzero : descendantBulkCoefficient odd m
          (fun w => cor d 0 (one :: bulk a :: w.map bulk)) = 0 := by
        apply descendantBulkCoefficient_eq_zero_of_forall_evaluate_eq_zero
        intro word hw
        rw [hS0]
        apply if_neg
        rintro ⟨hd, hw2⟩
        have hword : word = [] := by
          simpa using hw2
        have hperm : List.Perm word m.toMultiset.toList := by
          have hw' : word ∈ m.toMultiset.toList.permutations := by
            rwa [List.mem_toFinset] at hw
          rw [List.mem_permutations] at hw'
          exact hw'
        rw [hword] at hperm
        have hletters : m.toMultiset.toList = [] := by
          have := hperm.symm
          simpa using this
        have hm0 : m = 0 := by
          by_contra hmne
          obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
            by_contra hcon
            push_neg at hcon
            exact hmne (Finsupp.ext fun i => by rw [hcon i]; simp)
          have hmem : i ∈ m.toMultiset.toList := by
            rw [← Multiset.mem_coe, Multiset.coe_toList, Finsupp.mem_toMultiset]
            exact Finsupp.mem_support_iff.mpr hi
          rw [hletters] at hmem
          simp at hmem
        exact hdm ⟨hd, hm0⟩
      rw [hzero]
      simp
  | succ j =>
    rw [genusZeroFundamentalSolution_succ, genusZeroFundamentalSolution_succ]
    rw [if_neg (by simp [hmsne] : ¬ (d = 0 ∧ m + Finsupp.single a (1 : ℕ) = 0))]
    simp only [Bool.false_eq_true, ite_false, pow_zero, one_smul]
    rw [← map_smul, hinsA (j + 1)]
    have hfun : (fun w : List J => cor d (j + 1) (one :: bulk a :: w.map bulk)) =
        (fun w : List J => cor d j (bulk a :: w.map bulk)) := by
      funext w
      exact hS1 d j (bulk a) (w.map bulk)
    rw [hfun, map_smul]
    by_cases hdm : d = 0 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hdm
      rw [if_pos (show (0 : D) = 0 ∧ (0 : J →₀ ℕ) = 0 from ⟨rfl, rfl⟩), hDBC0]
      simp [hS2]
    · rw [if_neg hdm]

end HodgeAtoms
