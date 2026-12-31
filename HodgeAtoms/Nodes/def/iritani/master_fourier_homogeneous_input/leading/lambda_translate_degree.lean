module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_lambda_translate
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api

public section

namespace HodgeAtoms

set_option quotPrecheck false

variable {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]

/-- Multiplication of homogeneous Borel classes is homogeneous of the sum of
the degrees. -/
theorem borelCohomologyRing_homogeneous_mul (x y : BorelCohomologyRing F ℂ)
    {a b : ℕ} (hx : ∀ j ≠ a, x j = 0) (hy : ∀ j ≠ b, y j = 0) :
    ∀ j ≠ a + b, (x * y) j = 0 := by
  classical
  intro j hj
  rw [DirectSum.mul_eq_sum_support_ghas_mul, DirectSum.sum_apply]
  refine Finset.sum_eq_zero fun st hst => ?_
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
  have hs' : st.1 = a := by
    by_contra hne
    exact (DFinsupp.mem_support_iff.mp hs) (hx st.1 hne)
  have ht' : st.2 = b := by
    by_contra hne
    exact (DFinsupp.mem_support_iff.mp ht) (hy st.2 hne)
  exact DirectSum.of_eq_of_ne _ _ _ (by omega)

/-- Multiplication adds integer loop degrees. -/
theorem borelLoopIntegerDegree_mul_mem {m n : ℤ}
    {y z : BorelLoopCohomologyRing F ℂ}
    (hy : y ∈ borelLoopIntegerDegree (R := ℂ) F m)
    (hz : z ∈ borelLoopIntegerDegree (R := ℂ) F n) :
    y * z ∈ borelLoopIntegerDegree (R := ℂ) F (m + n) := by
  classical
  rw [mem_borelLoopIntegerDegree_iff] at hy hz ⊢
  intro t k h
  rw [Polynomial.coeff_mul, DirectSum.sum_apply]
  refine Finset.sum_eq_zero fun ab hab => ?_
  have hab' := Finset.mem_antidiagonal.mp hab
  rw [DirectSum.mul_eq_sum_support_ghas_mul, DirectSum.sum_apply]
  refine Finset.sum_eq_zero fun st hst => ?_
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
  have hs' : (st.1 : ℤ) + 2 * (ab.1 : ℤ) = m := by
    by_contra hne
    exact (DFinsupp.mem_support_iff.mp hs) (hy ab.1 st.1 hne)
  have ht' : (st.2 : ℤ) + 2 * (ab.2 : ℤ) = n := by
    by_contra hne
    exact (DFinsupp.mem_support_iff.mp ht) (hz ab.2 st.2 hne)
  refine DirectSum.of_eq_of_ne _ _ _ ?_
  omega

/-- A constant loop class whose Borel coefficient is homogeneous of degree
`k` lies in loop degree `k`. -/
theorem Polynomial_C_mem_borelLoopIntegerDegree (k : ℕ) (b : BorelCohomologyRing F ℂ)
    (hb : ∀ j ≠ k, b j = 0) :
    Polynomial.C b ∈ borelLoopIntegerDegree (R := ℂ) F (k : ℤ) := by
  rw [mem_borelLoopIntegerDegree_iff]
  intro t j hj
  by_cases ht : t = 0
  · subst ht
    rw [Polynomial.coeff_C_zero]
    exact hb j (fun h => hj (by rw [h]; simp))
  · rw [Polynomial.coeff_C_of_ne_zero ht]
    rfl

/-- Auxiliary degree-preservation statement for a ring homomorphism of loop
classes that fixes `z` and ordinary constants and sends the constant
equivariant parameter to a degree-two class `w`. -/
theorem borelLoopTranslate_aux_mem_borelLoopIntegerDegree
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (T : BorelLoopCohomologyRing F ℂ →+* BorelLoopCohomologyRing F ℂ)
    (w : BorelLoopCohomologyRing F ℂ)
    (hX : T Polynomial.X = Polynomial.X)
    (hClambda : T (Polynomial.C (borelLambda F ℂ)) = w)
    (hw : w ∈ borelLoopIntegerDegree (R := ℂ) F 2)
    (hCord : ∀ a : OrdinaryCohomologyRing F ℂ,
      T (Polynomial.C (ordinaryToBorelCohomology F htriv a)) =
        Polynomial.C (ordinaryToBorelCohomology F htriv a))
    (n : ℤ) (u : BorelLoopCohomologyRing F ℂ)
    (hu : u ∈ borelLoopIntegerDegree (R := ℂ) F n) :
    T u ∈ borelLoopIntegerDegree (R := ℂ) F n := by
  classical
  have hlam : ∀ j ≠ 2, (borelLambda F ℂ) j = 0 := by
    intro j hj
    rw [← of_borelLambda_two F ℂ]
    exact DirectSum.of_eq_of_ne _ _ _ hj
  have hone : ∀ j ≠ 0, (1 : BorelCohomologyRing F ℂ) j = 0 := by
    intro j hj
    rw [DirectSum.one_def]
    exact DirectSum.of_eq_of_ne _ _ _ hj
  have hlam_pow : ∀ (i j : ℕ), j ≠ 2 * i → ((borelLambda F ℂ) ^ i) j = 0 := by
    intro i
    induction i with
    | zero =>
      intro j hj
      rw [pow_zero]
      exact hone j (by simpa using hj)
    | succ i ih =>
      intro j hj
      rw [pow_succ]
      have h2 : 2 * (i + 1) = 2 * i + 2 := by ring
      rw [h2] at hj
      exact borelCohomologyRing_homogeneous_mul _ _ ih hlam j hj
  have hord : ∀ (s : ℕ)
      (v : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) s)
      (j : ℕ), j ≠ s →
      (ordinaryToBorelCohomology F htriv (DirectSum.of _ s v)) j = 0 := by
    intro s v j hj
    rw [ordinaryToBorelCohomology_apply_of]
    exact DirectSum.of_eq_of_ne _ _ _ hj
  have h1mem : (1 : BorelLoopCohomologyRing F ℂ) ∈
      borelLoopIntegerDegree (R := ℂ) F 0 := by
    rw [mem_borelLoopIntegerDegree_iff]
    intro t j hj
    rw [Polynomial.coeff_one]
    by_cases ht : t = 0
    · subst ht
      rw [if_pos rfl]
      exact hone j (fun h => hj (by rw [h]; simp))
    · rw [if_neg ht]
      rfl
  have hXmem : (Polynomial.X : BorelLoopCohomologyRing F ℂ) ∈
      borelLoopIntegerDegree (R := ℂ) F 2 := by
    rw [mem_borelLoopIntegerDegree_iff]
    intro t j hj
    rw [Polynomial.coeff_X]
    by_cases ht : t = 1
    · subst ht
      rw [if_pos rfl]
      exact hone j (fun h => hj (by rw [h]; norm_num))
    · rw [if_neg (fun h => ht h.symm)]
      rfl
  have hwp : ∀ i : ℕ, w ^ i ∈ borelLoopIntegerDegree (R := ℂ) F (2 * (i : ℤ)) := by
    intro i
    induction i with
    | zero => simpa using h1mem
    | succ i ih =>
      rw [pow_succ]
      have h := borelLoopIntegerDegree_mul_mem ih hw
      convert h using 2
      push_cast
      ring
  have hXpow : ∀ j : ℕ, (Polynomial.X : BorelLoopCohomologyRing F ℂ) ^ j ∈
      borelLoopIntegerDegree (R := ℂ) F (2 * (j : ℤ)) := by
    intro j
    induction j with
    | zero => simpa using h1mem
    | succ j ih =>
      rw [pow_succ]
      have h := borelLoopIntegerDegree_mul_mem ih hXmem
      convert h using 2
      push_cast
      ring
  have hC_homog : ∀ (k : ℕ) (b : BorelCohomologyRing F ℂ),
      (∀ j ≠ k, b j = 0) →
        T (Polynomial.C b) ∈ borelLoopIntegerDegree (R := ℂ) F (k : ℤ) := by
    intro k b hb
    set e := borelTrivialActionPolynomialEquiv F htriv with he_def
    set q := e.symm b with hq_def
    have hq : e q = b := RingEquiv.apply_symm_apply e b
    have he_term_eq : ∀ (i s : ℕ),
        e (Polynomial.monomial i (DirectSum.of _ s ((q.coeff i) s))) =
          ordinaryToBorelCohomology F htriv (DirectSum.of _ s ((q.coeff i) s)) *
            (borelLambda F ℂ) ^ i := by
      intro i s
      rw [he_def, ← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow,
        (borelTrivialActionPolynomialEquiv_spec F htriv).1,
        (borelTrivialActionPolynomialEquiv_spec F htriv).2]
    have he_term_homog : ∀ (i s j : ℕ), j ≠ s + 2 * i →
        (e (Polynomial.monomial i (DirectSum.of _ s ((q.coeff i) s)))) j = 0 := by
      intro i s j hj
      rw [he_term_eq]
      exact borelCohomologyRing_homogeneous_mul _ _ (hord s _)
        (fun t ht => hlam_pow i t ht) j hj
    set qk := ∑ i ∈ q.support, ∑ s ∈ (q.coeff i).support,
      if s + 2 * i = k then
        Polynomial.monomial i (DirectSum.of _ s ((q.coeff i) s)) else 0 with hqk_def
    set q' := ∑ i ∈ q.support, ∑ s ∈ (q.coeff i).support,
      if s + 2 * i = k then 0 else
        Polynomial.monomial i (DirectSum.of _ s ((q.coeff i) s)) with hq'_def
    have hsum : q = ∑ i ∈ q.support, ∑ s ∈ (q.coeff i).support,
        Polynomial.monomial i (DirectSum.of _ s ((q.coeff i) s)) := by
      nth_rewrite 1 [Polynomial.as_sum_support q]
      refine Finset.sum_congr rfl fun i _ => ?_
      nth_rewrite 1 [← DirectSum.sum_support_of (q.coeff i)]
      rw [map_sum]
    have hqq : q = qk + q' := by
      rw [hsum, hqk_def, hq'_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : s + 2 * i = k <;> simp [h]
    have heqk : ∀ j ≠ k, (e qk) j = 0 := by
      intro j hj
      rw [hqk_def, map_sum, DirectSum.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_sum, DirectSum.sum_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases h : s + 2 * i = k
      · rw [if_pos h]
        exact he_term_homog i s j (fun hh => hj (hh.trans h))
      · rw [if_neg h, map_zero]
        rfl
    have heq'k : (e q') k = 0 := by
      rw [hq'_def, map_sum, DirectSum.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_sum, DirectSum.sum_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases h : s + 2 * i = k
      · rw [if_pos h, map_zero]
        rfl
      · rw [if_neg h]
        exact he_term_homog i s k (fun hh => h hh.symm)
    have heq'_zero : e q' = 0 := by
      have h1 : e q = e qk + e q' := by rw [hqq, map_add]
      have h2 : e q' = e q - e qk := by
        rw [h1, add_comm (e qk) (e q'), add_sub_cancel_right]
      apply DirectSum.ext
      intro j
      by_cases hjk : j = k
      · subst hjk
        rw [heq'k]
        rfl
      · rw [h2, hq]
        simp only [DirectSum.sub_apply, hb j hjk, heqk j hjk, sub_zero]
        rfl
    have hq' : q' = 0 := e.injective (by rw [heq'_zero, map_zero])
    have hb_eq : b = e qk := by
      rw [← hq, hqq, hq', add_zero]
    rw [hb_eq, hqk_def]
    simp only [map_sum]
    refine sum_mem fun i _ => ?_
    refine sum_mem fun s _ => ?_
    by_cases h : s + 2 * i = k
    · rw [if_pos h, he_term_eq, map_mul, map_mul, map_pow, map_pow, hClambda,
        hCord]
      have hmem := borelLoopIntegerDegree_mul_mem
        (Polynomial_C_mem_borelLoopIntegerDegree s
          (ordinaryToBorelCohomology F htriv
            (DirectSum.of _ s ((q.coeff i) s)))
          (fun j hj => hord s _ j hj)) (hwp i)
      have hki : (s : ℤ) + 2 * (i : ℤ) = (k : ℤ) := by
        have hcast := congrArg (fun m : ℕ => (m : ℤ)) h
        push_cast at hcast
        omega
      rwa [hki] at hmem
    · rw [if_neg h]
      simp only [map_zero]
      exact Submodule.zero_mem _
  have hdecomp : u = ∑ j ∈ u.support, ∑ k ∈ (u.coeff j).support,
      Polynomial.monomial j (DirectSum.of _ k ((u.coeff j) k)) := by
    nth_rewrite 1 [Polynomial.as_sum_support u]
    refine Finset.sum_congr rfl fun j _ => ?_
    nth_rewrite 1 [← DirectSum.sum_support_of (u.coeff j)]
    rw [map_sum]
  rw [hdecomp, map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_sum]
  refine sum_mem fun k hk => ?_
  by_cases hkj : (k : ℤ) + 2 * (j : ℤ) = n
  · rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hX]
    have hmem := borelLoopIntegerDegree_mul_mem
      (hC_homog k (DirectSum.of _ k ((u.coeff j) k)) (fun t ht => DirectSum.of_eq_of_ne _ _ _ ht))
      (hXpow j)
    rwa [hkj] at hmem
  · exfalso
    exact (DFinsupp.mem_support_iff.mp hk)
      ((mem_borelLoopIntegerDegree_iff F n u).mp hu j k hkj)

/-- The equivariant parameter translation `e^{z∂λ}` preserves integer loop
degree. -/
theorem borelLoopLambdaTranslate_mem_borelLoopIntegerDegree
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (n : ℤ)
    (u : BorelLoopCohomologyRing F ℂ)
    (hu : u ∈ borelLoopIntegerDegree (R := ℂ) F n) :
    borelLoopLambdaTranslate F htriv u ∈
      borelLoopIntegerDegree (R := ℂ) F n := by
  have hlam : ∀ j ≠ 2, (borelLambda F ℂ) j = 0 := by
    intro j hj
    rw [← of_borelLambda_two F ℂ]
    exact DirectSum.of_eq_of_ne _ _ _ hj
  have h1mem : (1 : BorelLoopCohomologyRing F ℂ) ∈
      borelLoopIntegerDegree (R := ℂ) F 0 := by
    rw [mem_borelLoopIntegerDegree_iff]
    intro t j hj
    rw [Polynomial.coeff_one]
    by_cases ht : t = 0
    · subst ht
      rw [if_pos rfl, DirectSum.one_def]
      exact DirectSum.of_eq_of_ne _ _ _
        (fun h => hj (by rw [h]; simp))
    · rw [if_neg ht]
      rfl
  have hXmem : (Polynomial.X : BorelLoopCohomologyRing F ℂ) ∈
      borelLoopIntegerDegree (R := ℂ) F 2 := by
    rw [mem_borelLoopIntegerDegree_iff]
    intro t j hj
    rw [Polynomial.coeff_X]
    by_cases ht : t = 1
    · subst ht
      rw [if_pos rfl, DirectSum.one_def]
      exact DirectSum.of_eq_of_ne _ _ _
        (fun h => hj (by rw [h]; norm_num))
    · rw [if_neg (fun h => ht h.symm)]
      rfl
  have hw : (Polynomial.C (borelLambda F ℂ) + Polynomial.X :
      BorelLoopCohomologyRing F ℂ) ∈
      borelLoopIntegerDegree (R := ℂ) F 2 :=
    add_mem (Polynomial_C_mem_borelLoopIntegerDegree 2 _ hlam) hXmem
  exact borelLoopTranslate_aux_mem_borelLoopIntegerDegree htriv
    (borelLoopLambdaTranslate F htriv) _
    (borelLoopLambdaTranslate_X F htriv)
    (borelLoopLambdaTranslate_C_lambda F htriv) hw
    (fun a => borelLoopLambdaTranslate_C_ordinary F htriv a) n u hu

/-- The negative equivariant parameter translation `e^{-z∂λ}` preserves
integer loop degree. -/
theorem borelLoopLambdaTranslateNeg_mem_borelLoopIntegerDegree
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (n : ℤ)
    (u : BorelLoopCohomologyRing F ℂ)
    (hu : u ∈ borelLoopIntegerDegree (R := ℂ) F n) :
    borelLoopLambdaTranslateNeg F htriv u ∈
      borelLoopIntegerDegree (R := ℂ) F n := by
  have hlam : ∀ j ≠ 2, (borelLambda F ℂ) j = 0 := by
    intro j hj
    rw [← of_borelLambda_two F ℂ]
    exact DirectSum.of_eq_of_ne _ _ _ hj
  have h1mem : (1 : BorelLoopCohomologyRing F ℂ) ∈
      borelLoopIntegerDegree (R := ℂ) F 0 := by
    rw [mem_borelLoopIntegerDegree_iff]
    intro t j hj
    rw [Polynomial.coeff_one]
    by_cases ht : t = 0
    · subst ht
      rw [if_pos rfl, DirectSum.one_def]
      exact DirectSum.of_eq_of_ne _ _ _
        (fun h => hj (by rw [h]; simp))
    · rw [if_neg ht]
      rfl
  have hXmem : (Polynomial.X : BorelLoopCohomologyRing F ℂ) ∈
      borelLoopIntegerDegree (R := ℂ) F 2 := by
    rw [mem_borelLoopIntegerDegree_iff]
    intro t j hj
    rw [Polynomial.coeff_X]
    by_cases ht : t = 1
    · subst ht
      rw [if_pos rfl, DirectSum.one_def]
      exact DirectSum.of_eq_of_ne _ _ _
        (fun h => hj (by rw [h]; norm_num))
    · rw [if_neg (fun h => ht h.symm)]
      rfl
  have hw : (Polynomial.C (borelLambda F ℂ) - Polynomial.X :
      BorelLoopCohomologyRing F ℂ) ∈
      borelLoopIntegerDegree (R := ℂ) F 2 :=
    sub_mem (Polynomial_C_mem_borelLoopIntegerDegree 2 _ hlam) hXmem
  exact borelLoopTranslate_aux_mem_borelLoopIntegerDegree htriv
    (borelLoopLambdaTranslateNeg F htriv) _
    (borelLoopLambdaTranslateNeg_X F htriv)
    (borelLoopLambdaTranslateNeg_C_lambda F htriv) hw
    (fun a => borelLoopLambdaTranslateNeg_C_ordinary F htriv a) n u hu

end HodgeAtoms
