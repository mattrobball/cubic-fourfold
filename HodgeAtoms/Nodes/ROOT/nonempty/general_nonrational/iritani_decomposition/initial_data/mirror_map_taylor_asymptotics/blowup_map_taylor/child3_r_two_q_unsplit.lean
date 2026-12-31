module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.cor_degree_zero
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.cor_relations
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.product_relations
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic

public section

open scoped Classical
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- In a cone without opposite elements, if `x` plus the entries of a list equals a nonzero element
`q` which is not a sum of two nonzero elements of the cone, then either `x = q` and every entry is
zero, or `x = 0` and the entries sum to `q`. -/
theorem unsplittable_sum_cases {M : Type*} [AddCommMonoid M] (C : AddSubmonoid M)
    (hC0 : ∀ a ∈ C, ∀ b ∈ C, a + b = 0 → a = 0 ∧ b = 0) (q : M)
    (hprim : ∀ a ∈ C, ∀ b ∈ C, a + b = q → a = 0 ∨ b = 0)
    (x : M) (hx : x ∈ C) (L : List M) (hL : ∀ y ∈ L, y ∈ C) (h : x + L.sum = q) :
    (x = q ∧ ∀ y ∈ L, y = 0) ∨ (x = 0 ∧ L.sum = q) := by
  have hz : ∀ L : List M, (∀ y ∈ L, y ∈ C) → L.sum = 0 → ∀ y ∈ L, y = 0 := by
    intro L
    induction L with
    | nil => intro _ _ y hy; simp at hy
    | cons z L ih =>
      intro hL h y hy
      rw [List.sum_cons] at h
      obtain ⟨hz, hs⟩ := hC0 _ (hL z (List.mem_cons_self ..)) _
        (C.list_sum_mem fun y hy => hL y (List.mem_cons_of_mem _ hy)) h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hz
      · exact ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) hs y hy
  rcases hprim x hx _ (C.list_sum_mem hL) h with h0 | h0
  · exact Or.inr ⟨h0, by rwa [h0, zero_add] at h⟩
  · exact Or.inl ⟨by rwa [h0, add_zero] at h, hz L hL h0⟩

/-- At a cone element `q` which is not a sum of two nonzero elements, the raw terms of the
fundamental solution at inverse loop power one and no bulk parameters add up to the marked
parameter at `q`, when the marked input is the unit at exponent zero and vanishes at `q`. -/
theorem ordinaryFourierSolutionRawTerm_finsum_unsplittable
    {A H D I L J : Type*} [CommRing A] [Algebra ℚ A] [Ring H] [Module A H]
    [Zero D] [LinearOrder I] [Fintype I] [AddCommMonoid L] [LinearOrder J]
    (bulkDegree : J → ℤ) (exponent : D → L) (character : D → A) (b : Module.Basis I A H)
    (deg : I → ℕ) (B : H ≃ₗ[A] Module.Dual A H) (cor : D → ℕ → List H → Module.Dual A H)
    (τ : L → (J →₀ ℕ) → H) (v : L → (J →₀ ℕ) → Polynomial H)
    (hcor : ∀ x y, cor 0 0 [x, y] = B (x * y))
    (hcorU : ∀ d, d ≠ 0 → ∑ a, b.repr 1 a • cor d 0 [b a] = 0)
    (hunit : ∀ y, ∑ a, b.repr 1 a • (b a * y) = y)
    (hodd : ∀ a, b.repr 1 a ≠ 0 → decide (deg a % 2 = 1) = false)
    (C : AddSubmonoid L) (hC0 : ∀ a ∈ C, ∀ b ∈ C, a + b = 0 → a = 0 ∧ b = 0)
    (q : L) (hq : q ≠ 0) (hprim : ∀ a ∈ C, ∀ b ∈ C, a + b = q → a = 0 ∨ b = 0)
    (hexC : ∀ d, exponent d ∈ C) (hex0 : ∀ d, exponent d = 0 → d = 0) (hex00 : exponent 0 = 0)
    (hτ : ∀ l, l ∉ C → τ l 0 = 0) (hv : ∀ l, l ∉ C → v l 0 = 0)
    (hτ0 : τ 0 0 = 0) (hv0 : v 0 0 = 1) (hvq : v q 0 = 0)
    (hfin : (Function.support fun t =>
      ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v q 0 (-1) t).Finite)
    (hchar : character 0 = 1) :
    ∑ᶠ t, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v q 0 (-1) t =
      τ q 0 := by
  set W := fun t =>
    ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v q 0 (-1) t with hWdef
  let e₁ : D × I → D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ))) :=
    fun p => (p.1, 0, p.2, (0, 0), [])
  let e₂ : I × I → D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ))) :=
    fun p => (0, 0, p.1, (0, 0), [(p.2, (q, 0))])
  have hinj₁ : Function.Injective e₁ := by
    rintro ⟨d, a⟩ ⟨d', a'⟩ h
    simp only [e₁, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2.1
  have hinj₂ : Function.Injective e₂ := by
    rintro ⟨a, a'⟩ ⟨c, c'⟩ h
    simp only [e₂, Prod.mk.injEq, List.cons.injEq, true_and, and_true] at h
    exact Prod.ext h.1 h.2
  have hshape : ∀ t, W t ≠ 0 →
      (t.2.2.2.2 = [] ∧ ∃ p, e₁ p = t) ∨ (t.2.2.2.2 ≠ [] ∧ ∃ p, e₂ p = t) := by
    rintro ⟨d, k, a, ⟨w, μ⟩, F⟩ hs
    simp only [hWdef] at hs
    rw [ordinaryFourierSolutionRawTerm_def] at hs
    dsimp only at hs
    split_ifs at hs with hG
    · exact absurd rfl hs
    push Not at hG
    obtain ⟨hl, hm, -, -, -⟩ := hG
    rw [List.map_cons, List.sum_cons] at hl hm
    rw [List.map_map] at hl hm
    have hμ := (add_eq_zero.mp hm).1
    have hμF : ∀ y ∈ F, y.2.2 = 0 := fun y hy =>
      List.sum_eq_zero_iff.mp (add_eq_zero.mp hm).2 _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
    change μ = 0 at hμ
    subst hμ
    have hvne : (v w 0).coeff k ≠ 0 := fun h => hs (by simp [h])
    have hτne : ∀ y ∈ F, τ y.2.1 0 ≠ 0 := fun y hy h => hs (by
      rw [List.prod_eq_zero (List.mem_map.mpr ⟨y, hy, by
        rw [hμF y hy, h, map_zero, Finsupp.zero_apply]⟩), mul_zero, mul_zero, zero_smul])
    have hwC : w ∈ C := by
      by_contra h
      exact hvne (by rw [hv w h, Polynomial.coeff_zero])
    have hFC : ∀ y ∈ F.map (fun y : I × (L × (J →₀ ℕ)) => y.2.1), y ∈ C := by
      intro y hy
      obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
      by_contra h
      exact hτne y' hy' (hτ _ h)
    have hF0 : ∀ y ∈ F, y.2.1 ≠ 0 := fun y hy h => hτne y hy (by rw [h, hτ0])
    have hk : w = 0 → k = 0 := by
      intro hw
      by_contra hk
      apply hvne
      rw [hw, hv0, Polynomial.coeff_one, if_neg hk]
    have hnil : ∀ G : List (I × (L × (J →₀ ℕ))), (∀ y ∈ G, y ∈ F) →
        (∀ z ∈ G.map (fun y : I × (L × (J →₀ ℕ)) => y.2.1), z = 0) → G = [] := by
      intro G hG h
      rw [List.eq_nil_iff_forall_not_mem]
      intro y hy
      exact hF0 y (hG y hy) (h _ (List.mem_map.mpr ⟨y, hy, rfl⟩))
    change exponent d + (w + (F.map fun y : I × (L × (J →₀ ℕ)) => y.2.1).sum) = q at hl
    have hcons : ∀ z ∈ w :: F.map (fun y : I × (L × (J →₀ ℕ)) => y.2.1), z ∈ C := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hwC
      · exact hFC z hz
    rcases unsplittable_sum_cases C hC0 q hprim _ (hexC d)
        (w :: F.map (fun y : I × (L × (J →₀ ℕ)) => y.2.1)) hcons
        (by rw [List.sum_cons]; exact hl) with ⟨-, h0⟩ | ⟨hd, h0⟩
    · left
      have hw : w = 0 := h0 w (List.mem_cons_self ..)
      have hF : F = [] := hnil F (fun _ h => h) fun z hz => h0 z (List.mem_cons_of_mem _ hz)
      have hk0 := hk hw
      subst hw hF hk0
      exact ⟨rfl, (d, a), rfl⟩
    · right
      have hd0 : d = 0 := hex0 d hd
      rw [List.sum_cons] at h0
      rcases unsplittable_sum_cases C hC0 q hprim w hwC _ hFC h0 with ⟨hw, -⟩ | ⟨hw, h1⟩
      · exact absurd (by rw [hw, hvq, Polynomial.coeff_zero]) hvne
      have hk0 := hk hw
      rcases F with - | ⟨y, F'⟩
      · exact absurd h1.symm (by simpa using hq)
      have hyC : y.2.1 ∈ C := hFC _ (List.mem_cons_self ..)
      have hF'C : ∀ z ∈ F'.map (fun y : I × (L × (J →₀ ℕ)) => y.2.1), z ∈ C :=
        fun z hz => hFC z (List.mem_cons_of_mem _ hz)
      rw [List.map_cons, List.sum_cons] at h1
      rcases unsplittable_sum_cases C hC0 q hprim _ hyC _ hF'C h1 with ⟨hy, h2⟩ | ⟨hy, -⟩
      swap
      · exact absurd hy (hF0 y (List.mem_cons_self ..))
      have hF' : F' = [] := hnil F' (fun _ h => List.mem_cons_of_mem _ h) h2
      have hyμ : y.2.2 = 0 := hμF y (List.mem_cons_self ..)
      have hy' : y = (y.1, (q, 0)) := Prod.ext rfl (Prod.ext hy hyμ)
      subst hF' hd0 hk0 hw
      exact ⟨List.cons_ne_nil _ _, (a, y.1), congrArg
        (fun y' => ((0, 0, a, (0, 0), [y']) :
          D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ))))) hy'.symm⟩
  set W₁ := fun t : D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ))) =>
    if t.2.2.2.2 = [] then W t else 0 with hW₁
  set W₂ := fun t : D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ))) =>
    if t.2.2.2.2 = [] then 0 else W t with hW₂
  have hsplit : W = fun t => W₁ t + W₂ t := by
    funext t
    simp only [hW₁, hW₂]
    split_ifs <;> simp
  have hfin₁ : (Function.support W₁).Finite := hfin.subset fun t ht h => ht (by
    simp only [hW₁]; split_ifs <;> first | exact h | rfl)
  have hfin₂ : (Function.support W₂).Finite := hfin.subset fun t ht h => ht (by
    simp only [hW₂]; split_ifs <;> first | exact h | rfl)
  have hsub₁ : Function.support W₁ ⊆ Set.range e₁ := by
    intro t ht
    have h1 : t.2.2.2.2 = [] := by
      by_contra h
      exact ht (by simp only [hW₁, if_neg h])
    have h2 : W t ≠ 0 := by
      intro h
      exact ht (by simp only [hW₁, h, ite_self])
    rcases hshape t h2 with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h1 h
  have hsub₂ : Function.support W₂ ⊆ Set.range e₂ := by
    intro t ht
    have h1 : t.2.2.2.2 ≠ [] := fun h => ht (by simp only [hW₂, if_pos h])
    have h2 : W t ≠ 0 := by
      intro h
      exact ht (by simp only [hW₂, h, ite_self])
    rcases hshape t h2 with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h h1
    · exact h
  have hsum₁ : ∑ᶠ t, W₁ t = ∑ᶠ p, W (e₁ p) := by
    have h : ∑ᶠ t, W₁ t = ∑ᶠ p, W₁ (e₁ p) := by
      rw [← finsum_mem_range hinj₁, finsum_mem_def, Set.indicator_eq_self.mpr hsub₁]
    rw [h]
    exact finsum_congr fun p => by simp only [hW₁, e₁, if_true]
  have hsum₂ : ∑ᶠ t, W₂ t = ∑ᶠ p, W (e₂ p) := by
    have h : ∑ᶠ t, W₂ t = ∑ᶠ p, W₂ (e₂ p) := by
      rw [← finsum_mem_range hinj₂, finsum_mem_def, Set.indicator_eq_self.mpr hsub₂]
    rw [h]
    exact finsum_congr fun p => by simp only [hW₂, e₂, List.cons_ne_nil, if_false]
  have hzero : ∀ d, ∑ a, W (e₁ (d, a)) = 0 := by
    intro d
    by_cases hd : exponent d = q
    swap
    · refine Finset.sum_eq_zero fun a _ => ?_
      simp only [hWdef, e₁]
      rw [ordinaryFourierSolutionRawTerm_def]
      exact if_pos (Or.inl (by simpa using hd))
    have hd0 : d ≠ 0 := fun h => hq (by rw [← hd, h, hex00])
    obtain ⟨s, hs⟩ : ∃ s : A, ∀ a, W (e₁ (d, a)) = (s * b.repr 1 a) • B.symm (cor d 0 [b a]) := by
      refine ⟨((bulkKoszulSign bulkDegree
        ((((0 : L), (0 : J →₀ ℕ)) :: List.map Prod.snd ([] : List (I × (L × (J →₀ ℕ))))).flatMap
          fun x => x.2.toMultiset.sort).get : ℤ) : A) * character d,
        fun a => ?_⟩
      simp only [hWdef, e₁]
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      rw [if_neg]
      swap
      · rintro (h | h | h | h | ⟨j, -, h⟩)
        · exact h (by simp [hd])
        · exact h (by simp)
        · omega
        · exact h (by simp)
        · simp at h
      rw [show (((0 : ℕ) : ℤ) - -1).toNat = 0 + 1 by simp, genusZeroFundamentalSolution_succ,
        if_neg (fun h => hd0 h.1), hv0, Polynomial.coeff_one_zero]
      have hpow : (((([] : List (I × (L × (J →₀ ℕ)))).map Prod.fst : List I)) :
          Multiset I).toFinsupp = 0 := by simp
      rw [hpow, descendantBulkCoefficient_at_zero]
      simp
    calc ∑ a, W (e₁ (d, a)) = s • B.symm (∑ a, b.repr 1 a • cor d 0 [b a]) := by
          rw [map_sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [hs, map_smul, mul_smul]
      _ = 0 := by rw [hcorU d hd0, map_zero, smul_zero]
  have hval₂ : ∀ a a', W (e₂ (a, a')) = b.repr (τ q 0) a' • b.repr 1 a • (b a * b a') := by
    intro a a'
    simp only [hWdef, e₂]
    rw [ordinaryFourierSolutionRawTerm_def]
    dsimp only
    rw [if_neg]
    swap
    · rintro (h | h | h | h | ⟨j, -, h⟩)
      · exact h (by simp [hex00])
      · exact h (by simp)
      · omega
      · exact h (by simp)
      · simp at h
    have hpow : ((([(a', ((q, 0) : L × (J →₀ ℕ)))].map Prod.fst : List I)) :
        Multiset I).toFinsupp = Finsupp.single a' 1 := by simp
    have hpow0 : ¬ ((0 : D) = 0 ∧ (Finsupp.single a' 1 : I →₀ ℕ) = 0) := by simp
    rw [show (((0 : ℕ) : ℤ) - -1).toNat = 0 + 1 by simp, genusZeroFundamentalSolution_succ,
      hpow, if_neg hpow0, descendantBulkCoefficient_single, hv0, Polynomial.coeff_one_zero]
    have hB : B.symm (cor 0 0 (b a :: [a'].map b)) = b a * b a' := by
      rw [List.map_cons, List.map_nil, hcor, LinearEquiv.symm_apply_apply]
    rw [hB, hchar]
    by_cases hr : b.repr 1 a = 0
    · simp [hr]
    · rw [hodd a hr]
      have hnil : ∀ l : List J, l = [] → bulkKoszulSign bulkDegree l.get = 1 := by
        intro l hl
        subst hl
        exact bulkKoszulSign_empty _ _
      have hsign : bulkKoszulSign bulkDegree
          ((((0 : L), (0 : J →₀ ℕ)) :: List.map Prod.snd [(a', ((q, 0) : L × (J →₀ ℕ)))]).flatMap
            fun x => x.2.toMultiset.sort).get = 1 := hnil _ (by simp)
      rw [hsign]
      simp [smul_smul, mul_comm]
  change ∑ᶠ t, W t = τ q 0
  rw [hsplit, finsum_add_distrib hfin₁ hfin₂, hsum₁, hsum₂]
  have h₁ : ∑ᶠ p, W (e₁ p) = 0 := by
    have hfin' : (Function.support fun p => W (e₁ p)).Finite :=
      Set.Finite.preimage hinj₁.injOn hfin
    rw [finsum_curry _ hfin']
    refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    rw [finsum_eq_sum_of_fintype]
    exact hzero d
  rw [h₁, zero_add, finsum_eq_sum_of_fintype, Fintype.sum_prod_type_right]
  simp_rw [hval₂, ← Finset.smul_sum, hunit]
  exact b.sum_repr _

/-- At a cone element `q` which is not a sum of two nonzero elements, the fundamental solution of a
family whose input is the unit at exponent zero and vanishes at `q` has inverse loop coefficient
equal to the parameter at `q`. -/
theorem ordinaryFourierSolutionValue_unsplittable (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hVal : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out)
    (C : AddSubmonoid L) (hC0 : ∀ a ∈ C, ∀ b ∈ C, a + b = 0 → a = 0 ∧ b = 0)
    (q : L) (hq : q ≠ 0) (hprim : ∀ a ∈ C, ∀ b ∈ C, a + b = q → a = 0 ∨ b = 0)
    (hexC : ∀ d, exponent d ∈ C) (hex0 : ∀ d, exponent d = 0 → d = 0) (hex00 : exponent 0 = 0)
    (hchar : character 0 = 1)
    (hτ : ∀ l, l ∉ C → τ l 0 = 0) (hv : ∀ l, l ∉ C → v l 0 = 0)
    (hτ0 : τ 0 0 = 0) (hv0 : v 0 0 = 1) (hvq : v q 0 = 0) :
    out q 0 (-1) = τ q 0 := by
  obtain ⟨B, cor, hIn, h⟩ := (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent
    character τ v out).mp hVal
  obtain ⟨N, b, deg, hdeg⟩ := exists_homogeneous_basis_ordinaryCohomologyRing Y
  obtain ⟨hfin, hout⟩ := h N b deg hdeg q 0 (-1)
  rw [hout]
  refine ordinaryFourierSolutionRawTerm_finsum_unsplittable bulkDegree exponent character b deg B cor
    τ v ?_ ?_ ?_ ?_ C hC0 q hq hprim hexC hex0 hex00 hτ hv hτ0 hv0 hvq hfin hchar
  · intro x y
    refine LinearMap.ext fun z => ?_
    exact (cor_zero_pair Y B cor hIn 0 x y z).trans (if_pos rfl)
  · intro d hd
    obtain ⟨M, hM⟩ := hIn.2.1 d 0 1
    have hM1 : ∀ x, M.toLinearMap ![0] 0 x = cor d 0 [x] := by
      intro x
      have hu : Function.update ![(0 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)] 0 x = ![x] := by
        funext i
        rw [Subsingleton.elim i 0]
        simp
      rw [MultilinearMap.toLinearMap_apply, hu, hM]
      simp
    have h1 : cor d 0 [1] = 0 := by
      refine LinearMap.ext fun y => ?_
      exact (cor_unit Y B cor hIn d 0 [] (Or.inl hd) y).trans (if_pos rfl)
    calc ∑ a, b.repr 1 a • cor d 0 [b a]
        = M.toLinearMap ![0] 0 (∑ a, b.repr 1 a • b a) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [map_smul, hM1]
      _ = 0 := by rw [b.sum_repr, hM1, h1]
  · intro y
    simp_rw [← smul_mul_assoc]
    rw [← Finset.sum_mul, b.sum_repr, one_mul]
  · intro a ha
    have h0 : deg a = 0 := by
      by_contra h
      exact ha (basis_coord_eq_zero_of_deg_ne b deg hdeg 1 0 ⟨_, one_ordinaryCohomologyRing _⟩ a h)
    simp [h0]

end HodgeAtoms
