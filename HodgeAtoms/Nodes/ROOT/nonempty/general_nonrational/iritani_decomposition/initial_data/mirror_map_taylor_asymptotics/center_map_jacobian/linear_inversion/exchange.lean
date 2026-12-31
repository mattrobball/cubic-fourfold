module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.BigOperators
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Sort
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic

public section

open scoped Classical

namespace HodgeAtoms

/-- A product with exactly one marked factor is linear in that factor: averaging the products
over `j` averages the marked factor. If no factor is marked the products do not depend on `j`. -/
theorem sum_prod_one_marked {A γ J : Type*} [CommRing A] (x : J →₀ A) (μ : γ → Bool)
    (F : J → γ → A) (F' : γ → A)
    (h1 : ∀ y, μ y = true → F' y = x.sum fun j c => c * F j y)
    (h0 : ∀ j y, μ y = false → F j y = F' y) (L : List γ) :
    ((L.map μ).count true = 0 → ∀ j, (L.map (F j)).prod = (L.map F').prod) ∧
    ((L.map μ).count true = 1 →
      x.sum (fun j c => c * (L.map (F j)).prod) = (L.map F').prod) := by
  induction L with
  | nil => simp
  | cons y L ih =>
    cases hy : μ y with
    | false =>
      have hc : ((y :: L).map μ).count true = (L.map μ).count true := by simp [hy]
      rw [hc]
      refine ⟨fun h j => ?_, fun h => ?_⟩
      · rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, h0 j y hy, ih.1 h j]
      · rw [List.map_cons, List.prod_cons, ← ih.2 h, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [List.map_cons, List.prod_cons, h0 j y hy]
        ring
    | true =>
      have hc : ((y :: L).map μ).count true = (L.map μ).count true + 1 := by simp [hy]
      rw [hc]
      refine ⟨fun h => absurd h (Nat.succ_ne_zero _), fun h => ?_⟩
      have h' : (L.map μ).count true = 0 := by omega
      rw [List.map_cons, List.prod_cons, h1 y hy, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.map_cons, List.prod_cons, ih.1 h' j]
      ring

/-- The bulk exponents attached to a list of marks add up to the number of marks. -/
theorem sum_cond_single {J : Type*} (j : J) (L : List Bool) :
    (L.map fun f => cond f (Finsupp.single j 1) (0 : J →₀ ℕ)).sum =
      Finsupp.single j (L.count true) := by
  induction L with
  | nil => simp
  | cons f L ih =>
    cases f
    · rw [List.map_cons, List.sum_cons, ih, cond_false, zero_add,
        List.count_cons_of_ne (by decide)]
    · rw [List.map_cons, List.sum_cons, ih, List.count_cons_self, cond_true,
        ← Finsupp.single_add, add_comm]

/-- The letters of the sorted words of a list of exponents are the letters of the sum. -/
theorem coe_flatMap_sort {J M : Type*} [LinearOrder J] (L : List (M × (J →₀ ℕ))) :
    ((L.flatMap fun x => x.2.toMultiset.sort (· ≤ ·) : List J) : Multiset J) =
      (L.map Prod.snd).sum.toMultiset := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, map_add, ← ih, ← Multiset.coe_add,
      Multiset.sort_eq]

/-- An entry of a list of exponents with sum a single letter is zero or that letter. -/
theorem eq_zero_or_single_of_mem {J : Type*} (j : J) (L : List (J →₀ ℕ))
    (h : L.sum = Finsupp.single j 1) (m : J →₀ ℕ) (hm : m ∈ L)
    [Decidable (m ≠ 0)] :
    m = cond (decide (m ≠ 0)) (Finsupp.single j 1) 0 := by
  have hle : ∀ (L : List (J →₀ ℕ)), m ∈ L → ∀ i, m i ≤ L.sum i := by
    intro L
    induction L with
    | nil => intro h; simp at h
    | cons y L ih =>
      intro h i
      rw [List.sum_cons, Finsupp.add_apply]
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_add_right _ _
      · exact (ih h i).trans (Nat.le_add_left _ _)
  by_cases h0 : m = 0
  · simp [h0]
  · have hd : decide (m ≠ 0) = true := by simpa using h0
    rw [hd, cond_true]
    have hj : ∀ i, i ≠ j → m i = 0 := fun i hi => by
      have := hle L hm i
      rw [h, Finsupp.single_eq_of_ne hi] at this
      omega
    have hjj : m j ≤ 1 := by
      have := hle L hm j
      rwa [h, Finsupp.single_eq_same] at this
    have hj0 : m j ≠ 0 := fun hz => h0 (Finsupp.ext fun i => by
      by_cases hi : i = j
      · rw [hi, hz, Finsupp.zero_apply]
      · rw [hj i hi, Finsupp.zero_apply])
    refine Finsupp.ext fun i => ?_
    by_cases hi : i = j
    · rw [hi, Finsupp.single_eq_same]; omega
    · rw [hj i hi, Finsupp.single_eq_of_ne hi]

section

variable {A H D I L J : Type*} [CommRing A] [Algebra ℚ A] [Ring H] [Module A H]
    [Zero D] [LinearOrder I] [AddCommMonoid L] [LinearOrder J]

/-- The raw term of the solution value at a one-letter bulk exponent `j`, at the summation index
in which the blocks marked `true` carry the letter `j`. -/
theorem rawTerm_single_marked (bulkDegree : J → ℤ) (exponent : D → L) (character : D → A)
    (b : Module.Basis I A H) (deg : I → ℕ) (B : H ≃ₗ[A] Module.Dual A H)
    (cor : D → ℕ → List H → Module.Dual A H) (τ : L → (J →₀ ℕ) → H)
    (v : L → (J →₀ ℕ) → Polynomial H) (l : L) (z : ℤ) (j : J)
    (d : D) (k : ℕ) (a : I) (w : L) (f : Bool) (F : List (I × (L × Bool))) :
    ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v l
        (Finsupp.single j 1) z
        (d, k, a, (w, cond f (Finsupp.single j 1) 0),
          F.map fun y => (y.1, (y.2.1, cond y.2.2 (Finsupp.single j 1) 0))) =
      if exponent d + (w + (F.map fun y => y.2.1).sum) ≠ l ∨
          (f :: F.map fun y => y.2.2).count true ≠ 1 ∨ (k : ℤ) < z ∨
          ¬ (F.map Prod.fst).Pairwise (· ≤ ·) then 0
      else (character d * (b.repr ((v w (cond f (Finsupp.single j 1) 0)).coeff k) a *
          (F.map fun y => b.repr (τ y.2.1 (cond y.2.2 (Finsupp.single j 1) 0)) y.1).prod)) •
        genusZeroFundamentalSolution B b (fun i => decide (deg i % 2 = 1)) cor (b a)
          (decide (deg a % 2 = 1)) d ((F.map Prod.fst : List I) : Multiset I).toFinsupp
          ((k : ℤ) - z).toNat := by
  have hlab : (F.map fun y => ((y.1, (y.2.1, cond y.2.2 (Finsupp.single j 1) 0)) :
      I × (L × (J →₀ ℕ)))).map Prod.fst = F.map Prod.fst := by
    rw [List.map_map]; rfl
  have hprod : ((F.map fun y => ((y.1, (y.2.1, cond y.2.2 (Finsupp.single j 1) 0)) :
      I × (L × (J →₀ ℕ)))).map fun x => b.repr (τ x.2.1 x.2.2) x.1) =
      F.map fun y => b.repr (τ y.2.1 (cond y.2.2 (Finsupp.single j 1) 0)) y.1 := by
    rw [List.map_map]; rfl
  have hb1 : ((((w, cond f (Finsupp.single j 1) 0) : L × (J →₀ ℕ)) ::
      (F.map fun y => ((y.1, (y.2.1, cond y.2.2 (Finsupp.single j 1) 0)) :
        I × (L × (J →₀ ℕ)))).map Prod.snd).map Prod.fst).sum =
      w + (F.map fun y => y.2.1).sum := by
    rw [List.map_cons, List.sum_cons, List.map_map, List.map_map]; rfl
  have hb2 : ((((w, cond f (Finsupp.single j 1) 0) : L × (J →₀ ℕ)) ::
      (F.map fun y => ((y.1, (y.2.1, cond y.2.2 (Finsupp.single j 1) 0)) :
        I × (L × (J →₀ ℕ)))).map Prod.snd).map Prod.snd).sum =
      Finsupp.single j ((f :: F.map fun y => y.2.2).count true) := by
    rw [← sum_cond_single, List.map_cons, List.map_cons, List.map_map, List.map_map,
      List.map_map]; rfl
  rw [ordinaryFourierSolutionRawTerm_def]
  dsimp only
  rw [hlab, hprod, hb1, hb2]
  by_cases hG : exponent d + (w + (F.map fun y => y.2.1).sum) ≠ l ∨
      (f :: F.map fun y => y.2.2).count true ≠ 1 ∨ (k : ℤ) < z ∨
      ¬ (F.map Prod.fst).Pairwise (· ≤ ·)
  · rw [ite_eq_left hG]
    refine ite_eq_left ?_
    rcases hG with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl fun h' => h (Finsupp.single_injective j h'))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rw [ite_eq_right hG]
    push Not at hG
    obtain ⟨h1, h2, h3, h4⟩ := hG
    have hword : (((w, cond f (Finsupp.single j 1) 0) : L × (J →₀ ℕ)) ::
        (F.map fun y => ((y.1, (y.2.1, cond y.2.2 (Finsupp.single j 1) 0)) :
          I × (L × (J →₀ ℕ)))).map Prod.snd).flatMap
          (fun x => x.2.toMultiset.sort (· ≤ ·)) = [j] := by
      rw [← Multiset.coe_eq_singleton, coe_flatMap_sort, hb2, h2, Finsupp.toMultiset_single,
        one_nsmul]
    have hsign : bulkKoszulSign bulkDegree ([j] : List J).get = 1 :=
      (congrArg (bulkKoszulSign bulkDegree) (funext fun i : Fin 1 => by
        rw [Subsingleton.elim i 0]; rfl)).trans (bulkKoszulSign_one bulkDegree j)
    have hodd : ¬ ∃ j', Odd (bulkDegree j') ∧ 1 < (Finsupp.single j 1 : J →₀ ℕ) j' := by
      rintro ⟨j', -, h⟩
      rw [Finsupp.single_apply] at h
      split_ifs at h <;> omega
    rw [ite_eq_right (by
      rintro (h | h | h | h | h)
      · exact h h1
      · exact h (by rw [h2])
      · omega
      · exact h h4
      · exact hodd h), hword, hsign, Int.cast_one, one_mul]

/-- Exchange: a finite combination of solution values at one-letter bulk exponents is one finite
sum over marked indices, in which the marked block carries the combined data. -/
@[blueprint "sum_ordinary_fourier_raw_single"]
theorem sum_finsum_rawTerm_single (bulkDegree : J → ℤ) (exponent : D → L) (character : D → A)
    (b : Module.Basis I A H) (deg : I → ℕ) (B : H ≃ₗ[A] Module.Dual A H)
    (cor : D → ℕ → List H → Module.Dual A H) (τ : L → (J →₀ ℕ) → H)
    (v : L → (J →₀ ℕ) → Polynomial H) (l : L) (z : ℤ) (x : J →₀ A)
    (t' : L → Bool → H) (v' : L → Bool → Polynomial H)
    (ht1 : ∀ l, t' l true = x.sum fun j c => c • τ l (Finsupp.single j 1))
    (ht0 : ∀ l, t' l false = τ l 0)
    (hv1 : ∀ l, v' l true = x.sum fun j c => c • v l (Finsupp.single j 1))
    (hv0 : ∀ l, v' l false = v l 0)
    (hfin : ∀ j, (Function.support (ordinaryFourierSolutionRawTerm bulkDegree exponent character
      b deg B cor τ v l (Finsupp.single j 1) z)).Finite)
    (W : D × ℕ × I × (L × Bool) × List (I × (L × Bool)) → H)
    (hW : ∀ d k a w f F, W (d, k, a, (w, f), F) =
      if exponent d + (w + (F.map fun y => y.2.1).sum) ≠ l ∨
          (f :: F.map fun y => y.2.2).count true ≠ 1 ∨ (k : ℤ) < z ∨
          ¬ (F.map Prod.fst).Pairwise (· ≤ ·) then 0
      else (character d * (b.repr ((v' w f).coeff k) a *
          (F.map fun y => b.repr (t' y.2.1 y.2.2) y.1).prod)) •
        genusZeroFundamentalSolution B b (fun i => decide (deg i % 2 = 1)) cor (b a)
          (decide (deg a % 2 = 1)) d ((F.map Prod.fst : List I) : Multiset I).toFinsupp
          ((k : ℤ) - z).toNat) :
    x.sum (fun j c => c • ∑ᶠ t, ordinaryFourierSolutionRawTerm bulkDegree exponent character
      b deg B cor τ v l (Finsupp.single j 1) z t) = ∑ᶠ s, W s := by
  let e : J → D × ℕ × I × (L × Bool) × List (I × (L × Bool)) →
      D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ))) := fun j s =>
    (s.1, s.2.1, s.2.2.1, (s.2.2.2.1.1, cond s.2.2.2.1.2 (Finsupp.single j 1) 0),
      s.2.2.2.2.map fun y => (y.1, (y.2.1, cond y.2.2 (Finsupp.single j 1) 0)))
  have hcond : ∀ j : J, Function.Injective fun f : Bool =>
      cond f (Finsupp.single j 1) (0 : J →₀ ℕ) := by
    intro j f g h
    have h' := DFunLike.congr_fun h j
    cases f <;> cases g <;> simp at h' ⊢
  have hinj : ∀ j, Function.Injective (e j) := by
    rintro j ⟨d, k, a, ⟨w, f⟩, F⟩ ⟨d', k', a', ⟨w', f'⟩, F'⟩ h
    simp only [e, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, ⟨rfl, hf⟩, hF⟩ := h
    have hmap : Function.Injective fun y : I × (L × Bool) =>
        ((y.1, (y.2.1, cond y.2.2 (Finsupp.single j 1) 0)) : I × (L × (J →₀ ℕ))) := by
      rintro ⟨i, w, f⟩ ⟨i', w', f'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, hf⟩ := h
      rw [hcond j hf]
    rw [hcond j hf, List.map_injective_iff.mpr hmap hF]
  have hrange : ∀ j t, ordinaryFourierSolutionRawTerm bulkDegree exponent character
      b deg B cor τ v l (Finsupp.single j 1) z t ≠ 0 → t ∈ Set.range (e j) := by
    rintro j ⟨d, k, a, ⟨w, m⟩, F⟩ ht
    have hsum : ((((w, m) : L × (J →₀ ℕ)) :: F.map Prod.snd).map Prod.snd).sum =
        Finsupp.single j 1 := by
      by_contra hne
      apply ht
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      exact ite_eq_left (Or.inr (Or.inl hne))
    have hmem := eq_zero_or_single_of_mem j _ hsum
    refine ⟨(d, k, a, (w, decide (m ≠ 0)), F.map fun y => (y.1, (y.2.1, decide (y.2.2 ≠ 0)))), ?_⟩
    have hm := hmem m (by simp)
    have hF : (F.map fun y => ((y.1, (y.2.1, decide (y.2.2 ≠ 0))) : I × (L × Bool))).map
        (fun y => ((y.1, (y.2.1, cond y.2.2 (Finsupp.single j 1) 0)) : I × (L × (J →₀ ℕ)))) =
        F := by
      rw [List.map_map]
      refine (List.map_congr_left fun y hy => ?_).trans (List.map_id F)
      have hy' := hmem y.2.2 (by
        rw [List.map_cons, List.map_map]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, hy, rfl⟩))
      exact Prod.ext rfl (Prod.ext rfl hy'.symm)
    exact congrArg₂ (fun m' F' => (d, k, a, (w, m'), F')) hm.symm hF
  have hpull : ∀ j, ∑ᶠ t, ordinaryFourierSolutionRawTerm bulkDegree exponent character
      b deg B cor τ v l (Finsupp.single j 1) z t =
      ∑ᶠ s, ordinaryFourierSolutionRawTerm bulkDegree exponent character
      b deg B cor τ v l (Finsupp.single j 1) z (e j s) := by
    intro j
    rw [← finsum_mem_range (hinj j)]
    refine finsum_congr fun t => ?_
    by_cases ht : t ∈ Set.range (e j)
    · rw [finsum_eq_if, ite_eq_left ht]
    · rw [finsum_eq_if, ite_eq_right ht]
      by_contra h
      exact ht (hrange j t h)
  have hfin' : ∀ j, (Function.support fun s => ordinaryFourierSolutionRawTerm bulkDegree exponent
      character b deg B cor τ v l (Finsupp.single j 1) z (e j s)).Finite := fun j =>
    (hfin j).preimage ((hinj j).injOn)
  have hterm : ∀ s, W s = ∑ j ∈ x.support, x j • ordinaryFourierSolutionRawTerm bulkDegree
      exponent character b deg B cor τ v l (Finsupp.single j 1) z (e j s) := by
    rintro ⟨d, k, a, ⟨w, f⟩, F⟩
    rw [hW]
    simp only [e]
    simp_rw [rawTerm_single_marked]
    by_cases hG : exponent d + (w + (F.map fun y => y.2.1).sum) ≠ l ∨
        (f :: F.map fun y => y.2.2).count true ≠ 1 ∨ (k : ℤ) < z ∨
        ¬ (F.map Prod.fst).Pairwise (· ≤ ·)
    · rw [ite_eq_left hG]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [ite_eq_left hG, smul_zero]
    · simp_rw [ite_eq_right hG, smul_smul]
      rw [← Finset.sum_smul]
      refine congrArg (· • _) ?_
      push Not at hG
      have hc := hG.2.1
      have hprod := sum_prod_one_marked x (fun y : I × (L × Bool) => y.2.2)
        (fun j y => b.repr (τ y.2.1 (cond y.2.2 (Finsupp.single j 1) 0)) y.1)
        (fun y => b.repr (t' y.2.1 y.2.2) y.1)
        (fun y hy => by
          rw [hy, ht1, Finsupp.sum, map_sum, Finsupp.finsetSum_apply, Finsupp.sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, cond_true])
        (fun j y hy => by rw [hy, ht0, cond_false]) F
      cases f with
      | false =>
        have hc' : (F.map fun y => y.2.2).count true = 1 := by simpa using hc
        rw [← hprod.2 hc', Finsupp.sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hv0, cond_false]
        ring
      | true =>
        have hc' : (F.map fun y => y.2.2).count true = 0 := by
          rw [List.count_cons_self] at hc; omega
        have hv : b.repr ((v' w true).coeff k) a =
            ∑ j ∈ x.support, x j * b.repr ((v w (Finsupp.single j 1)).coeff k) a := by
          rw [hv1, Finsupp.sum, Polynomial.finsetSum_coeff, map_sum, Finsupp.finsetSum_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.coeff_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
        rw [hv, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hprod.1 hc' j, cond_true]
        ring
  rw [finsum_congr hterm, finsum_sum_comm x.support (fun s j => x j •
    ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v l
      (Finsupp.single j 1) z (e j s)) fun j _ =>
    (hfin' j).subset (Function.support_const_smul_subset (x j) _), Finsupp.sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hpull j]
  exact smul_finsum' _ (hfin' j)

end

end HodgeAtoms
