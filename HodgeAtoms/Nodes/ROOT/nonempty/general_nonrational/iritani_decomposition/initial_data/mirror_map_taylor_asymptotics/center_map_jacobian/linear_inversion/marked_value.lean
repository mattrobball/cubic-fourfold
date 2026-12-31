module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic

public section

open scoped Classical

namespace HodgeAtoms

/-- Members of a cone without opposite elements whose sum is zero are all zero. -/
theorem eq_zero_of_mem_of_list_sum_eq_zero {M : Type*} [AddCommMonoid M] (Q : AddSubmonoid M)
    (hQ : ∀ a ∈ Q, ∀ b ∈ Q, a + b = 0 → a = 0 ∧ b = 0) (L : List M) (hL : ∀ y ∈ L, y ∈ Q)
    (h : L.sum = 0) : ∀ y ∈ L, y = 0 := by
  induction L with
  | nil => intro y hy; simp at hy
  | cons x L ih =>
    rw [List.sum_cons] at h
    obtain ⟨hx, hs⟩ := hQ _ (hL x (List.mem_cons_self ..)) _
      (Q.list_sum_mem fun y hy => hL y (List.mem_cons_of_mem _ hy)) h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) hs y hy

/-- If unmarked entries are at least `1` and marked ones at least `k₀`, the sum is at least
`(number of marks) * (k₀ - 1) + length`. -/
theorem marked_sum_lower_bound {γ : Type*} (μ : γ → Bool) (e : γ → ℤ) (k₀ : ℤ) (L : List γ)
    (h : ∀ y ∈ L, (μ y = true → k₀ ≤ e y) ∧ (μ y = false → 1 ≤ e y)) :
    ((L.map μ).count true : ℤ) * (k₀ - 1) + L.length ≤ (L.map e).sum := by
  induction L with
  | nil => simp
  | cons y L ih =>
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hy := h y (List.mem_cons_self ..)
    rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons]
    cases hm : μ y with
    | false =>
      have := hy.2 hm
      rw [List.count_cons_of_ne (by decide)]
      push_cast
      linarith
    | true =>
      have := hy.1 hm
      rw [List.count_cons_self]
      push_cast
      linarith

/-- At the lowest exponent `k₀` at which the marked data is nonzero, the marked sum of the
solution value has only two terms: the marked input, and the marked parameter paired with the
unit input at inverse loop power one. -/
@[blueprint "ordinary_fourier_marked_lowest_value"]
theorem finsum_marked_lowest {A H D I Lam : Type*} [CommRing A] [Algebra ℚ A] [Ring H]
    [Module A H] [Zero D] [LinearOrder I] [Fintype I] [AddCommMonoid Lam]
    (exponent : D → Lam × ℤ) (character : D → A) (b : Module.Basis I A H) (odd : I → Bool)
    (B : H ≃ₗ[A] Module.Dual A H) (cor : D → ℕ → List H → Module.Dual A H)
    (hcor : ∀ x y, cor 0 0 [x, y] = B (x * y))
    (hunit : ∀ y, ∑ a, b.repr 1 a • (b a * y) = y)
    (hodd : ∀ a, b.repr 1 a ≠ 0 → odd a = false)
    (Q : AddSubmonoid Lam) (hQ : ∀ a ∈ Q, ∀ b ∈ Q, a + b = 0 → a = 0 ∧ b = 0)
    (hexQ : ∀ d, (exponent d).1 ∈ Q) (hex0 : ∀ d, (exponent d).1 = 0 → d = 0)
    (hex00 : exponent 0 = 0) (hchar : character 0 = 1)
    (t : Lam × ℤ → Bool → H) (v : Lam × ℤ → Bool → Polynomial H) (k₀ : ℤ)
    (hsupp : ∀ (l : Lam) (k : ℤ) f, l ∉ Q → t (l, k) f = 0 ∧ v (l, k) f = 0)
    (h0 : ∀ k : ℤ, k ≤ 0 → t (0, k) false = 0 ∧ v (0, k) false = if k = 0 then 1 else 0)
    (h1 : ∀ k < k₀, t (0, k) true = 0 ∧ v (0, k) true = 0)
    (z : ℤ) (hz : -1 ≤ z)
    (W : D × ℕ × I × ((Lam × ℤ) × Bool) × List (I × ((Lam × ℤ) × Bool)) → H)
    (hW : ∀ d k a w f F, W (d, k, a, (w, f), F) =
      if exponent d + (w + (F.map fun y : I × ((Lam × ℤ) × Bool) => y.2.1).sum) ≠ (0, k₀) ∨
          (f :: F.map fun y => y.2.2).count true ≠ 1 ∨ (k : ℤ) < z ∨
          ¬ (F.map Prod.fst).Pairwise (· ≤ ·) then 0
      else (character d * (b.repr ((v w f).coeff k) a *
          (F.map fun y => b.repr (t y.2.1 y.2.2) y.1).prod)) •
        genusZeroFundamentalSolution B b odd cor (b a) (odd a) d
          ((F.map Prod.fst : List I) : Multiset I).toFinsupp ((k : ℤ) - z).toNat) :
    ∑ᶠ s, W s = (if 0 ≤ z then (v (0, k₀) true).coeff z.toNat else 0) +
      (if z = -1 then t (0, k₀) true else 0) := by
  let e₁ : I → D × ℕ × I × ((Lam × ℤ) × Bool) × List (I × ((Lam × ℤ) × Bool)) := fun a =>
    (0, z.toNat, a, ((0, k₀), true), [])
  let e₂ : I × I → D × ℕ × I × ((Lam × ℤ) × Bool) × List (I × ((Lam × ℤ) × Bool)) := fun a =>
    (0, 0, a.1, ((0, 0), false), [(a.2, ((0, k₀), true))])
  have hinj₁ : Function.Injective e₁ := fun _ _ h => congrArg (fun s => s.2.2.1) h
  have hinj₂ : Function.Injective e₂ := by
    rintro ⟨a, a'⟩ ⟨c, c'⟩ h
    simp only [e₂, Prod.mk.injEq, List.cons.injEq, true_and, and_true] at h
    exact Prod.ext h.1 h.2
  -- the shape of a nonzero term
  have hshape : ∀ s, W s ≠ 0 → (∃ a, e₁ a = s) ∨ ∃ a, e₂ a = s := by
    rintro ⟨d, k, a, ⟨⟨w₁, w₂⟩, f⟩, F⟩ hs
    rw [hW] at hs
    have hG : ¬ _ := fun h => hs (ite_eq_left h)
    rw [ite_eq_right hG] at hs
    push Not at hG
    obtain ⟨hl, hc, hkz, -⟩ := hG
    have hvne : (v (w₁, w₂) f).coeff k ≠ 0 := fun h => hs (by simp [h])
    have hvne' : v (w₁, w₂) f ≠ 0 := fun h => hvne (by rw [h, Polynomial.coeff_zero])
    have hfac : ∀ y ∈ F, t y.2.1 y.2.2 ≠ 0 := fun y hy h => hs (by
      rw [List.prod_eq_zero (List.mem_map.mpr ⟨y, hy, by rw [h, map_zero, Finsupp.zero_apply]⟩),
        mul_zero, mul_zero, zero_smul])
    have hMne : genusZeroFundamentalSolution B b odd cor (b a) (odd a) d
        ((F.map Prod.fst : List I) : Multiset I).toFinsupp ((k : ℤ) - z).toNat ≠ 0 :=
      fun h => hs (by rw [h, smul_zero])
    have hsum1 : (F.map fun y : I × ((Lam × ℤ) × Bool) => y.2.1).sum.1 =
        (F.map fun y : I × ((Lam × ℤ) × Bool) => y.2.1.1).sum := by
      rw [← AddMonoidHom.coe_fst, map_list_sum, List.map_map]; rfl
    have hsum2 : (F.map fun y : I × ((Lam × ℤ) × Bool) => y.2.1).sum.2 =
        (F.map fun y : I × ((Lam × ℤ) × Bool) => y.2.1.2).sum := by
      rw [← AddMonoidHom.coe_snd, map_list_sum, List.map_map]; rfl
    have hl1 : (exponent d).1 + (w₁ + (F.map fun y : I × ((Lam × ℤ) × Bool) => y.2.1.1).sum) = 0 := by
      rw [← hsum1]; exact congrArg Prod.fst hl
    have hl2 : (exponent d).2 + (w₂ + (F.map fun y : I × ((Lam × ℤ) × Bool) => y.2.1.2).sum) = k₀ := by
      rw [← hsum2]; exact congrArg Prod.snd hl
    have hwQ : w₁ ∈ Q := by
      by_contra h
      exact hvne' (hsupp _ _ _ h).2
    have hFQ : ∀ y ∈ F.map (fun y : I × ((Lam × ℤ) × Bool) => y.2.1.1), y ∈ Q := by
      intro y hy
      obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
      by_contra h
      exact hfac y' hy' (hsupp _ y'.2.1.2 _ h).1
    obtain ⟨hd1, hr⟩ := hQ _ (hexQ d) _ (Q.add_mem hwQ (Q.list_sum_mem hFQ)) hl1
    obtain ⟨hw1, hr⟩ := hQ _ hwQ _ (Q.list_sum_mem hFQ) hr
    have hF1 := eq_zero_of_mem_of_list_sum_eq_zero Q hQ _ hFQ hr
    have hd : d = 0 := hex0 d hd1
    subst hd
    subst hw1
    rw [hex00, Prod.snd_zero, zero_add] at hl2
    have hFe : ∀ y ∈ F, y.2.1 = (0, y.2.1.2) := fun y hy =>
      Prod.ext (hF1 _ (List.mem_map.mpr ⟨y, hy, rfl⟩)) rfl
    have hbound := marked_sum_lower_bound (fun y : I × ((Lam × ℤ) × Bool) => y.2.2)
      (fun y => y.2.1.2) k₀ F (fun y hy => by
        have hy0 := hfac y hy
        rw [hFe y hy] at hy0
        refine ⟨fun hf => ?_, fun hf => ?_⟩
        · by_contra h
          rw [hf] at hy0
          exact hy0 (h1 _ (not_le.mp h)).1
        · by_contra h
          rw [hf] at hy0
          exact hy0 (h0 _ (by omega)).1)
    cases f with
    | true =>
      left
      have hc' : (F.map fun y => y.2.2).count true = 0 := by
        rw [List.count_cons_self] at hc; omega
      have hw2 : k₀ ≤ w₂ := by
        by_contra h
        exact hvne' (h1 _ (not_le.mp h)).2
      rw [hc', Nat.cast_zero, zero_mul, zero_add] at hbound
      have hlen : F.length = 0 := by omega
      have hF : F = [] := List.length_eq_zero_iff.mp hlen
      subst hF
      have hw : w₂ = k₀ := by simpa using hl2
      subst hw
      have hk : ((k : ℤ) - z).toNat = 0 := by
        by_contra hne
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
        apply hMne
        rw [hn, Nat.succ_eq_add_one, genusZeroFundamentalSolution_succ]
        exact ite_eq_left ⟨rfl, by simp⟩
      have hk' : k = z.toNat := by omega
      exact ⟨a, by rw [hk']⟩
    | false =>
      right
      have hc' : (F.map fun y => y.2.2).count true = 1 := by simpa using hc
      have hw2 : 0 ≤ w₂ := by
        by_contra h
        have := (h0 w₂ (by omega)).2
        rw [ite_eq_right (by omega)] at this
        exact hvne' this
      rw [hc', Nat.cast_one, one_mul] at hbound
      have hlen : 1 ≤ F.length := by
        rcases F with - | ⟨y, F⟩
        · simp at hc'
        · simp
      have hlen1 : F.length = 1 := by omega
      have hw0 : w₂ = 0 := by omega
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hlen1
      subst hw0
      have hy2 : y.2.2 = true := by
        by_contra h
        rw [Bool.not_eq_true] at h
        simp [h] at hc'
      have hy1 : y.2.1.2 = k₀ := by simpa using hl2
      have hy : y = (y.1, ((0, k₀), true)) := by
        have := hFe y (List.mem_cons_self ..)
        rw [hy1] at this
        exact Prod.ext rfl (Prod.ext this hy2)
      have hk : k = 0 := by
        by_contra h
        apply hvne
        rw [(h0 0 le_rfl).2, ite_eq_left rfl, Polynomial.coeff_one, ite_eq_right h]
      refine ⟨(a, y.1), ?_⟩
      rw [hk]
      exact congrArg (fun y' => ((0, 0, a, ((0, 0), false), [y']) :
        D × ℕ × I × ((Lam × ℤ) × Bool) × List (I × ((Lam × ℤ) × Bool)))) hy.symm
  -- the two kinds of terms
  have hval₁ : ∀ a, W (e₁ a) =
      if 0 ≤ z then b.repr ((v (0, k₀) true).coeff z.toNat) a • b a else 0 := by
    intro a
    simp only [e₁]
    rw [hW]
    have hG : ¬ (exponent 0 + (((0, k₀) : Lam × ℤ) +
        (([] : List (I × ((Lam × ℤ) × Bool))).map fun y => y.2.1).sum) ≠ (0, k₀) ∨
        (true :: ([] : List (I × ((Lam × ℤ) × Bool))).map fun y => y.2.2).count true ≠ 1 ∨
        ((z.toNat : ℕ) : ℤ) < z ∨
        ¬ (([] : List (I × ((Lam × ℤ) × Bool))).map Prod.fst).Pairwise (· ≤ ·)) := by
      rintro (h | h | h | h)
      · exact h (by simp [hex00])
      · exact h (by simp)
      · omega
      · exact h (by simp)
    rw [ite_eq_right hG, hchar]
    by_cases h : 0 ≤ z
    · rw [ite_eq_left h, show ((z.toNat : ℤ) - z).toNat = 0 by omega,
        genusZeroFundamentalSolution_zero, ite_eq_left ⟨rfl, by simp⟩]
      simp
    · rw [ite_eq_right h, show ((z.toNat : ℤ) - z).toNat = 0 + 1 by omega,
        genusZeroFundamentalSolution_succ, ite_eq_left ⟨rfl, by simp⟩, smul_zero]
  have hval₂ : ∀ a : I × I, W (e₂ a) =
      if z = -1 then b.repr (t (0, k₀) true) a.2 • b.repr 1 a.1 • (b a.1 * b a.2) else 0 := by
    rintro ⟨a, a'⟩
    simp only [e₂]
    rw [hW]
    by_cases hz0 : 0 < z
    · rw [ite_eq_left (Or.inr (Or.inr (Or.inl (by simpa using hz0)))), ite_eq_right (by omega)]
    have hG : ¬ (exponent 0 + (((0, 0) : Lam × ℤ) +
        ([(a', (((0, k₀) : Lam × ℤ), true))].map fun y => y.2.1).sum) ≠ (0, k₀) ∨
        (false :: [(a', (((0, k₀) : Lam × ℤ), true))].map fun y => y.2.2).count true ≠ 1 ∨
        ((0 : ℕ) : ℤ) < z ∨
        ¬ ([(a', (((0, k₀) : Lam × ℤ), true))].map Prod.fst).Pairwise (· ≤ ·)) := by
      rintro (h | h | h | h)
      · exact h (by simp [hex00])
      · exact h (by simp)
      · exact hz0 (by simpa using h)
      · exact h (by simp)
    have hpow : (([(a', (((0, k₀) : Lam × ℤ), true))].map Prod.fst : List I) :
        Multiset I).toFinsupp = Finsupp.single a' 1 := by
      simp
    have hpow0 : ¬ ((0 : D) = 0 ∧ (Finsupp.single a' 1 : I →₀ ℕ) = 0) := by simp
    rw [ite_eq_right hG, hchar, hpow, (h0 0 le_rfl).2, ite_eq_left rfl]
    rcases (by omega : z = 0 ∨ z = -1) with rfl | rfl
    · rw [ite_eq_right (by omega), show (((0 : ℕ) : ℤ) - 0).toNat = 0 by simp,
        genusZeroFundamentalSolution_zero, ite_eq_right hpow0, smul_zero]
    · rw [ite_eq_left rfl, show (((0 : ℕ) : ℤ) - -1).toNat = 0 + 1 by simp,
        genusZeroFundamentalSolution_succ, ite_eq_right hpow0, descendantBulkCoefficient_single]
      have hB : B.symm (cor 0 0 (b a :: [a'].map b)) = b a * b a' := by
        rw [List.map_cons, List.map_nil, hcor, LinearEquiv.symm_apply_apply]
      rw [hB, Polynomial.coeff_one_zero]
      by_cases hr : b.repr 1 a = 0
      · simp [hr]
      · rw [hodd a hr]
        simp [smul_smul, mul_comm]
  have hsub : Function.support W ⊆
      ((Finset.univ.image e₁ ∪ Finset.univ.image e₂ : Finset _) : Set _) := by
    intro s hs
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases hshape s hs with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact Or.inl ⟨a, Finset.mem_univ _, ha⟩
    · exact Or.inr ⟨a, Finset.mem_univ _, ha⟩
  have hdisj : Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂) := by
    rw [Finset.disjoint_left]
    intro s h h'
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨c, -, hc⟩ := Finset.mem_image.mp h'
    have := congrArg (fun s => s.2.2.2.1.2) hc
    simp [e₁, e₂] at this
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_union hdisj,
    Finset.sum_image fun _ _ _ _ h => hinj₁ h, Finset.sum_image fun _ _ _ _ h => hinj₂ h,
    Finset.sum_congr rfl fun a _ => hval₁ a, Finset.sum_congr rfl fun a _ => hval₂ a]
  refine congrArg₂ (· + ·) ?_ ?_
  · split_ifs
    · exact b.sum_repr _
    · exact Finset.sum_const_zero
  · split_ifs
    · rw [Fintype.sum_prod_type_right]
      simp_rw [← Finset.smul_sum, hunit]
      exact b.sum_repr _
    · exact Finset.sum_const_zero

end HodgeAtoms
