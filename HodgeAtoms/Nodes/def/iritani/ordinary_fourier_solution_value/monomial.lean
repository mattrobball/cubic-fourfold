module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.uniqueness
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.monomial.sign

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

section RawTerm

variable {A H D I L J : Type*} [CommRing A] [Algebra ℚ A] [Ring H] [Module A H]
  [Zero D] [LinearOrder I] [LinearOrder J]

/-- The raw summand of `X * v` at polynomial degree `k + 1` and loop exponent `z` is the raw
summand of `v` at degree `k` and loop exponent `z - 1`. -/
private theorem rawTerm_X_mul_succ [AddCommMonoid L] (bulkDegree : J → ℤ) (exponent : D → L)
    (character : D → A) (b : Module.Basis I A H) (deg : I → ℕ) (B : H ≃ₗ[A] Module.Dual A H)
    (cor : D → ℕ → List H → Module.Dual A H) (τ : L → (J →₀ ℕ) → H)
    (v : L → (J →₀ ℕ) → Polynomial H) (l : L) (m : J →₀ ℕ) (z : ℤ)
    (d : D) (k : ℕ) (a : I) (x : L) (n : J →₀ ℕ) (factors : List (I × (L × (J →₀ ℕ)))) :
    ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ
        (fun l m => Polynomial.X * v l m) l m z (d, k + 1, a, (x, n), factors) =
      ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v l m (z - 1)
        (d, k, a, (x, n), factors) := by
  have hiff : ((k + 1 : ℕ) : ℤ) < z ↔ (k : ℤ) < z - 1 := by
    push_cast
    omega
  simp only [ordinaryFourierSolutionRawTerm_def]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exfalso
    exact h₂ (by
      rcases h₁ with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (hiff.mp h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exfalso
    exact h₁ (by
      rcases h₂ with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (hiff.mpr h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
  · rw [Polynomial.coeff_X_mul]
    congr 2
    push_cast
    ring

/-- The raw summand of `X * v` at polynomial degree `0` vanishes. -/
private theorem rawTerm_X_mul_zero [AddCommMonoid L] (bulkDegree : J → ℤ) (exponent : D → L)
    (character : D → A) (b : Module.Basis I A H) (deg : I → ℕ) (B : H ≃ₗ[A] Module.Dual A H)
    (cor : D → ℕ → List H → Module.Dual A H) (τ : L → (J →₀ ℕ) → H)
    (v : L → (J →₀ ℕ) → Polynomial H) (l : L) (m : J →₀ ℕ) (z : ℤ)
    (d : D) (a : I) (x : L) (n : J →₀ ℕ) (factors : List (I × (L × (J →₀ ℕ)))) :
    ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ
        (fun l m => Polynomial.X * v l m) l m z (d, 0, a, (x, n), factors) = 0 := by
  simp only [ordinaryFourierSolutionRawTerm_def]
  split_ifs
  · rfl
  · simp

/-- The cast Koszul sign identity behind `rawTerm_monomial_mul`, in the commutative ring `A`. -/
private theorem monomial_sign_cast (theta : J → ℤ) (m₀ n' m : J →₀ ℕ) (w : List J)
    (hu : (((n'.toMultiset.sort ++ w : List J) : Multiset J)) = (m - m₀).toMultiset)
    (hodd_tot : ∀ j, Odd (theta j) → (m₀ + n') j ≤ 1)
    (hodd_u : ∀ j, Odd (theta j) → (m₀ + (m - m₀)) j ≤ 1) (s : (J →₀ ℕ) → A)
    (hsnew : s (m₀ + n') = ((bulkKoszulSign theta
      (m₀.toMultiset.sort (· ≤ ·) ++ n'.toMultiset.sort (· ≤ ·)).get : ℤ) : A))
    (hsm : s m = ((bulkKoszulSign theta
      (m₀.toMultiset.sort (· ≤ ·) ++ (m - m₀).toMultiset.sort (· ≤ ·)).get : ℤ) : A)) :
    ((bulkKoszulSign theta ((m₀ + n').toMultiset.sort ++ w).get : ℤ) : A) * s (m₀ + n') =
      s m * ((bulkKoszulSign theta (n'.toMultiset.sort ++ w).get : ℤ) : A) := by
  have hS1 := bulkKoszulSign_sort_add_append_mul theta m₀ n' w hodd_tot
  have hS2 := bulkKoszulSign_sort_append_eq_sort_append_mul theta m₀ (m - m₀)
    (n'.toMultiset.sort ++ w) hu hodd_u
  rw [hsnew, hsm, ← Int.cast_mul, ← Int.cast_mul, hS1, List.append_assoc]
  congr 1

/-- Scalar algebra behind `rawTerm_monomial_mul`: rearranging the scalar coefficient of a raw
summand around the sign identity. -/
private theorem monomial_scalar_eq (sn so sm snew ch rp pr : A) (h : sn * snew = sm * so) :
    sn * ch * ((snew * rp) * pr) = sm * (so * ch * (rp * pr)) := by
  calc sn * ch * ((snew * rp) * pr) = (sn * snew) * (ch * (rp * pr)) := by ring
    _ = (sm * so) * (ch * (rp * pr)) := by rw [h]
    _ = sm * (so * ch * (rp * pr)) := by ring

/-- The raw summand of a monomial multiple of the positive input at the block `m₀ + n'` is the
scalar multiple by the value at the output monomial of the raw summand at the block `n'`. -/
private theorem rawTerm_monomial_mul [AddCommMonoid L] (bulkDegree : J → ℤ) (exponent : D → L)
    (character : D → A) (b : Module.Basis I A H) (deg : I → ℕ) (B : H ≃ₗ[A] Module.Dual A H)
    (cor : D → ℕ → List H → Module.Dual A H) (τ : L → (J →₀ ℕ) → H) (m₀ : J →₀ ℕ)
    (s : (J →₀ ℕ) → A)
    (hsign : ∀ m' : J →₀ ℕ, m₀ ≤ m' → (∀ j, Odd (bulkDegree j) → m' j ≤ 1) →
      s m' = ((bulkKoszulSign bulkDegree
        (m₀.toMultiset.sort (· ≤ ·) ++ (m' - m₀).toMultiset.sort (· ≤ ·)).get : ℤ) : A))
    (hsle : ∀ m' : J →₀ ℕ, ¬ m₀ ≤ m' → s m' = 0)
    (hsodd : ∀ m' : J →₀ ℕ, (∃ j, Odd (bulkDegree j) ∧ 1 < m' j) → s m' = 0)
    (v : L → (J →₀ ℕ) → Polynomial H) (l : L) (m : J →₀ ℕ) (z : ℤ)
    (d : D) (k : ℕ) (a : I) (x : L) (n' : J →₀ ℕ) (factors : List (I × (L × (J →₀ ℕ)))) :
    ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ
        (fun l m' => s m' • v l (m' - m₀)) l m z (d, k, a, (x, m₀ + n'), factors) =
      s m • ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v l
        (m - m₀) z (d, k, a, (x, n'), factors) := by
  have hcancel : (m₀ + n') - m₀ = n' := by
    ext j
    have e1 : ((m₀ + n') - m₀) j = (m₀ + n') j - m₀ j := rfl
    rw [e1, Finsupp.add_apply]
    omega
  simp only [ordinaryFourierSolutionRawTerm_def]
  split_ifs with h₁ h₂ h₂
  · exact (smul_zero _).symm
  · -- New guard holds, old guard fails: then `s m = 0`.
    have hsm : s m = 0 := by
      push Not at h₂
      obtain ⟨hexp, hsumold, hk, hpair, -⟩ := h₂
      simp only [List.map_cons, List.sum_cons] at hsumold
      rcases h₁ with h | h | h | h | h
      · exact absurd hexp h
      · have hnot : ¬ m₀ ≤ m := by
          intro hle
          apply h
          simp only [List.map_cons, List.sum_cons]
          calc (m₀ + n') + ((factors.map Prod.snd).map Prod.snd).sum
              = m₀ + (n' + ((factors.map Prod.snd).map Prod.snd).sum) := add_assoc _ _ _
            _ = m₀ + (m - m₀) := by rw [hsumold]
            _ = m := add_tsub_cancel_of_le hle
        exact hsle m hnot
      · exact absurd h (not_lt.mpr hk)
      · exact absurd hpair h
      · exact hsodd m h
    rw [hsm, zero_smul]
  · -- New guard fails, old guard holds: impossible.
    exfalso
    push Not at h₁
    obtain ⟨hexp, hsumnew, hk, hpair, hoddnew⟩ := h₁
    simp only [List.map_cons, List.sum_cons] at hsumnew
    have h1 : m₀ + (n' + ((factors.map Prod.snd).map Prod.snd).sum) = m :=
      (add_assoc m₀ n' ((factors.map Prod.snd).map Prod.snd).sum).symm.trans hsumnew
    have hold : n' + ((factors.map Prod.snd).map Prod.snd).sum = m - m₀ := by
      ext j
      have hj := congrArg (fun f : J →₀ ℕ => f j) h1
      simp only [Finsupp.add_apply] at hj ⊢
      have e1 : (m - m₀) j = m j - m₀ j := rfl
      rw [e1]
      omega
    rcases h₂ with h | h | h | h | h
    · exact h hexp
    · exact h (by simpa using hold)
    · exact absurd h (not_lt.mpr hk)
    · exact h hpair
    · obtain ⟨j, hjodd, hjgt⟩ := h
      exact not_lt.mpr (hoddnew j hjodd) (lt_of_lt_of_le hjgt (Nat.sub_le _ _))
  · -- Both guards fail: compare the nonzero summands.
    push Not at h₁ h₂
    obtain ⟨-, hsumnew, -, -, hoddnew⟩ := h₁
    obtain ⟨-, hsumold, -, -, -⟩ := h₂
    simp only [List.map_cons, List.sum_cons] at hsumnew hsumold
    have h1 : m₀ + (n' + ((factors.map Prod.snd).map Prod.snd).sum) = m :=
      (add_assoc m₀ n' ((factors.map Prod.snd).map Prod.snd).sum).symm.trans hsumnew
    have hle_m : m₀ ≤ m := by
      rw [← h1]
      exact le_self_add
    have hodd_m : ∀ j, Odd (bulkDegree j) → m j ≤ 1 := hoddnew
    have hodd_tot : ∀ j, Odd (bulkDegree j) → (m₀ + n') j ≤ 1 := by
      intro j hj
      have hjle := congrArg (fun f : J →₀ ℕ => f j) hsumnew
      rw [Finsupp.add_apply] at hjle
      have hle : (m₀ + n') j ≤ m j := by omega
      exact le_trans hle (hodd_m j hj)
    have hw : ∀ l : List (L × (J →₀ ℕ)),
        ((l.flatMap fun y => y.2.toMultiset.sort : List J) : Multiset J) =
          ((l.map Prod.snd).sum).toMultiset := by
      intro l
      induction l with
      | nil => simp
      | cons p l ih =>
        simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
        rw [← Multiset.coe_add, Multiset.sort_eq, ih, ← Finsupp.toMultiset_add]
    have hu : (((n'.toMultiset.sort ++
          (factors.map Prod.snd).flatMap (fun y => y.2.toMultiset.sort) : List J) :
          Multiset J)) = (m - m₀).toMultiset := by
      calc (((n'.toMultiset.sort ++
              (factors.map Prod.snd).flatMap (fun y => y.2.toMultiset.sort) : List J) :
              Multiset J))
          = n'.toMultiset + (((factors.map Prod.snd).flatMap
              (fun y => y.2.toMultiset.sort) : List J) : Multiset J) := by
            rw [← Multiset.coe_add, Multiset.sort_eq]
        _ = n'.toMultiset + (((factors.map Prod.snd).map Prod.snd).sum).toMultiset := by
            rw [hw]
        _ = (m - m₀).toMultiset := by
            rw [← Finsupp.toMultiset_add, hsumold]
    have hodd_u : ∀ j, Odd (bulkDegree j) → (m₀ + (m - m₀)) j ≤ 1 := by
      intro j hj
      have e := congrArg (fun f : J →₀ ℕ => f j) (add_tsub_cancel_of_le hle_m)
      rw [e]
      exact hodd_m j hj
    have hsm_new : s (m₀ + n') = ((bulkKoszulSign bulkDegree
        (m₀.toMultiset.sort (· ≤ ·) ++ n'.toMultiset.sort (· ≤ ·)).get : ℤ) : A) := by
      have hh := hsign (m₀ + n') le_self_add hodd_tot
      rw [hcancel] at hh
      exact hh
    have hsm : s m = ((bulkKoszulSign bulkDegree
        (m₀.toMultiset.sort (· ≤ ·) ++ (m - m₀).toMultiset.sort (· ≤ ·)).get : ℤ) : A) :=
      hsign m hle_m hodd_m
    have hsignA := monomial_sign_cast bulkDegree m₀ n' m
      ((factors.map Prod.snd).flatMap fun y => y.2.toMultiset.sort) hu hodd_tot hodd_u s
      hsm_new hsm
    rw [smul_smul, hcancel, Polynomial.coeff_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact congrArg₂ HSMul.hSMul (monomial_scalar_eq _ _ _ _ _ _ _ hsignA) rfl

/-- The raw summand of a monomial multiple of the positive input vanishes at a block not
above `m₀`. -/
private theorem rawTerm_monomial_mul_eq_zero_of_not_le [AddCommMonoid L] (bulkDegree : J → ℤ)
    (exponent : D → L)
    (character : D → A) (b : Module.Basis I A H) (deg : I → ℕ) (B : H ≃ₗ[A] Module.Dual A H)
    (cor : D → ℕ → List H → Module.Dual A H) (τ : L → (J →₀ ℕ) → H) (m₀ : J →₀ ℕ)
    (s : (J →₀ ℕ) → A) (hsle : ∀ m' : J →₀ ℕ, ¬ m₀ ≤ m' → s m' = 0)
    (v : L → (J →₀ ℕ) → Polynomial H) (l : L) (m : J →₀ ℕ) (z : ℤ)
    (d : D) (k : ℕ) (a : I) (x : L) (n : J →₀ ℕ) (factors : List (I × (L × (J →₀ ℕ)))) :
    ¬ m₀ ≤ n →
    ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ
        (fun l m' => s m' • v l (m' - m₀)) l m z (d, k, a, (x, n), factors) = 0 := by
  intro hn
  simp only [ordinaryFourierSolutionRawTerm_def]
  split_ifs
  · rfl
  · simp [hsle n hn]

end RawTerm

variable (Y : SmoothProjectiveComplexVariety) {L J : Type} [LinearOrder J] (bulkDegree : J → ℤ)

open scoped Classical in
/-- Multiplying the positive input on the left by a bulk monomial `m₀`, with the sign which sorts
the product word, multiplies the solution value in the same way. -/
@[blueprint "ordinary_fourier_solution_value_monomial_mul"]
theorem ordinaryFourierSolutionValue_monomial_mul [AddCommMonoid L]
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (m₀ : J →₀ ℕ)
    {v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)}
    {out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out) :
    let c (m : J →₀ ℕ) : ℤ := if m₀ ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
      bulkKoszulSign bulkDegree (m₀.toMultiset.sort ++ (m - m₀).toMultiset.sort).get else 0
    OrdinaryFourierSolutionValue Y bulkDegree exponent character τ
      (fun l m => c m • v l (m - m₀)) (fun l m z => c m • out l (m - m₀) z) := by
  set s : (J →₀ ℕ) → ℂ := fun m => (((if m₀ ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
    bulkKoszulSign bulkDegree (m₀.toMultiset.sort ++ (m - m₀).toMultiset.sort).get
    else 0 : ℤ)) : ℂ) with hs_def
  have hsle : ∀ m' : J →₀ ℕ, ¬ m₀ ≤ m' → s m' = 0 := by
    intro m' hm'
    rw [hs_def]
    dsimp only
    rw [if_neg (fun h => hm' h.1)]
    simp
  have hsodd : ∀ m' : J →₀ ℕ, (∃ j, Odd (bulkDegree j) ∧ 1 < m' j) → s m' = 0 := by
    rintro m' ⟨j, hj, hgt⟩
    rw [hs_def]
    dsimp only
    rw [if_neg (fun h => not_lt.mpr (h.2 j hj) hgt)]
    simp
  have hsign : ∀ m' : J →₀ ℕ, m₀ ≤ m' → (∀ j, Odd (bulkDegree j) → m' j ≤ 1) →
      s m' = ((bulkKoszulSign bulkDegree
        (m₀.toMultiset.sort (· ≤ ·) ++ (m' - m₀).toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) := by
    intro m' hle hodd
    rw [hs_def]
    dsimp only
    rw [if_pos ⟨hle, hodd⟩]
  have hveq : (fun l m => (if m₀ ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
        bulkKoszulSign bulkDegree (m₀.toMultiset.sort ++ (m - m₀).toMultiset.sort).get
        else 0) • v l (m - m₀)) =
      (fun l m => s m • v l (m - m₀)) :=
    funext fun l => funext fun m => (Int.cast_smul_eq_zsmul ℂ _ _).symm
  have houteq : (fun l m z => (if m₀ ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
        bulkKoszulSign bulkDegree (m₀.toMultiset.sort ++ (m - m₀).toMultiset.sort).get
        else 0) • out l (m - m₀) z) =
      (fun l m z => s m • out l (m - m₀) z) :=
    funext fun l => funext fun m => funext fun z => (Int.cast_smul_eq_zsmul ℂ _ _).symm
  obtain ⟨B, cor, hin, hv⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ v out).mp h
  have hmain : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ
      (fun l m => s m • v l (m - m₀)) (fun l m z => s m • out l (m - m₀) z) := by
    classical
    refine (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ _ _).mpr
      ⟨B, cor, hin, fun N b deg hb l m z => ?_⟩
    have h₁ := hv N b deg hb l (m - m₀) z
    let φ : (effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N × (L × (J →₀ ℕ)) ×
        List (Fin N × (L × (J →₀ ℕ)))) →
        (effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N × (L × (J →₀ ℕ)) ×
        List (Fin N × (L × (J →₀ ℕ)))) :=
      fun ⟨d, k, a, ⟨x, n'⟩, factors⟩ => (d, k, a, (x, m₀ + n'), factors)
    have hφinj : Function.Injective φ := by
      intro s₁ t hst
      obtain ⟨d, k, a, ⟨x, n'⟩, f⟩ := s₁
      obtain ⟨d', k', a', ⟨x', n''⟩, f'⟩ := t
      simp only [φ, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl, rfl, ⟨rfl, hn⟩, rfl⟩ := hst
      have hnn : n' = n'' := add_left_cancel hn
      subst hnn
      rfl
    have hterm : ∀ s₁, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ
          (fun l m => s m • v l (m - m₀)) l m z (φ s₁) =
        s m • ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v l
          (m - m₀) z s₁ := by
      intro s₁
      obtain ⟨d, k, a, ⟨x, n'⟩, f⟩ := s₁
      exact rawTerm_monomial_mul bulkDegree exponent character b deg B cor τ m₀ s hsign hsle
        hsodd v l m z d k a x n' f
    have hsuppImg : Function.support (ordinaryFourierSolutionRawTerm bulkDegree exponent
          character b deg B cor τ (fun l m => s m • v l (m - m₀)) l m z) ⊆
        φ '' Function.support (ordinaryFourierSolutionRawTerm bulkDegree exponent character
          b deg B cor τ v l (m - m₀) z) := by
      intro t ht
      obtain ⟨d, k, a, ⟨x, n⟩, f⟩ := t
      by_cases hn : m₀ ≤ n
      · have hφ : φ (d, k, a, (x, n - m₀), f) = (d, k, a, (x, n), f) := by
          show (d, k, a, (x, m₀ + (n - m₀)), f) = (d, k, a, (x, n), f)
          rw [add_tsub_cancel_of_le hn]
        refine ⟨(d, k, a, (x, n - m₀), f), ?_, hφ⟩
        rw [Function.mem_support] at ht ⊢
        intro hzero
        apply ht
        have hh := hterm (d, k, a, (x, n - m₀), f)
        rw [hφ, hzero, smul_zero] at hh
        exact hh
      · exfalso
        apply ht
        exact rawTerm_monomial_mul_eq_zero_of_not_le bulkDegree exponent character b deg B cor τ
          m₀ s hsle v l m z d k a x n f hn
    dsimp only at h₁ ⊢
    refine ⟨(h₁.1.image φ).subset hsuppImg, ?_⟩
    have hsupp : Function.support (ordinaryFourierSolutionRawTerm bulkDegree exponent
          character b deg B cor τ (fun l m => s m • v l (m - m₀)) l m z) ⊆
        ↑(h₁.1.toFinset.image φ) := by
      intro t ht
      obtain ⟨s₁, hs₁, rfl⟩ := hsuppImg ht
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s₁, by simpa using hs₁, rfl⟩)
    have hsuppφ : Function.support (fun s₁ => ordinaryFourierSolutionRawTerm bulkDegree
          exponent character b deg B cor τ (fun l m => s m • v l (m - m₀)) l m z (φ s₁)) ⊆
        ↑h₁.1.toFinset := by
      intro s₁ hs₁
      rw [Function.mem_support] at hs₁
      have hold : ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ
            v l (m - m₀) z s₁ ≠ 0 :=
        fun h0 => hs₁ (by rw [hterm s₁, h0, smul_zero])
      exact Finset.mem_coe.mpr (by simpa using hold)
    calc s m • out l (m - m₀) z
        = s m • ∑ᶠ s₁, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B
            cor τ v l (m - m₀) z s₁ := by rw [h₁.2]
      _ = ∑ᶠ s₁, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ
            (fun l m => s m • v l (m - m₀)) l m z (φ s₁) := by
          rw [smul_finsum' _ h₁.1]
          congr 1
          funext s₁
          exact (hterm s₁).symm
      _ = ∑ s₁ ∈ h₁.1.toFinset, ordinaryFourierSolutionRawTerm bulkDegree exponent character
            b deg B cor τ (fun l m => s m • v l (m - m₀)) l m z (φ s₁) :=
          finsum_eq_sum_of_support_subset _ hsuppφ
      _ = ∑ t ∈ h₁.1.toFinset.image φ, ordinaryFourierSolutionRawTerm bulkDegree exponent
            character b deg B cor τ (fun l m => s m • v l (m - m₀)) l m z t := by
          rw [Finset.sum_image hφinj.injOn]
      _ = ∑ᶠ t, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ
            (fun l m => s m • v l (m - m₀)) l m z t :=
          (finsum_eq_sum_of_support_subset _ hsupp).symm
  dsimp only at ⊢
  rw [hveq, houteq]
  exact hmain

/-- Multiplying the positive input by the loop parameter `z` shifts the solution value. -/
@[blueprint "ordinary_fourier_solution_value_X_mul"]
theorem ordinaryFourierSolutionValue_X_mul [AddCommMonoid L]
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    {v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)}
    {out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out) :
    OrdinaryFourierSolutionValue Y bulkDegree exponent character τ
      (fun l m => Polynomial.X * v l m) (fun l m z => out l m (z - 1)) := by
  classical
  obtain ⟨B, cor, hin, hv⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ v out).mp h
  refine (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ _ _).mpr
    ⟨B, cor, hin, fun N b deg hb l m z => ?_⟩
  have h₁ := hv N b deg hb l m (z - 1)
  let e : (effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N × (L × (J →₀ ℕ)) ×
      List (Fin N × (L × (J →₀ ℕ)))) →
      (effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N × (L × (J →₀ ℕ)) ×
      List (Fin N × (L × (J →₀ ℕ)))) :=
    fun ⟨d, k, a, xn, factors⟩ => (d, k + 1, a, xn, factors)
  have heinj : Function.Injective e := by
    intro s t hst
    obtain ⟨d, k, a, xn, factors⟩ := s
    obtain ⟨d', k', a', xn', factors'⟩ := t
    simp only [e, Prod.mk.injEq] at hst
    obtain ⟨rfl, hk, rfl, rfl, rfl⟩ := hst
    have hk' : k = k' := by omega
    subst hk'
    rfl
  have hterm : ∀ s, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ
        (fun l m => Polynomial.X * v l m) l m z (e s) =
      ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v l m (z - 1) s := by
    intro s
    obtain ⟨d, k, a, ⟨x, n⟩, factors⟩ := s
    exact rawTerm_X_mul_succ bulkDegree exponent character b deg B cor τ v l m z d k a x n factors
  have hsuppImg : Function.support (ordinaryFourierSolutionRawTerm bulkDegree exponent character
        b deg B cor τ (fun l m => Polynomial.X * v l m) l m z) ⊆
      e '' Function.support (ordinaryFourierSolutionRawTerm bulkDegree exponent character
        b deg B cor τ v l m (z - 1)) := by
    intro t ht
    obtain ⟨d, k, a, ⟨x, n⟩, factors⟩ := t
    cases k with
    | zero =>
      exfalso
      apply ht
      exact rawTerm_X_mul_zero bulkDegree exponent character b deg B cor τ v l m z d a x n factors
    | succ k =>
      refine ⟨(d, k, a, (x, n), factors), ?_, rfl⟩
      rw [Function.mem_support] at ht ⊢
      rw [← hterm]
      exact ht
  dsimp only at h₁ ⊢
  refine ⟨h₁.1.image e |>.subset hsuppImg, ?_⟩
  rw [h₁.2]
  have hsupp : Function.support (ordinaryFourierSolutionRawTerm bulkDegree exponent character
        b deg B cor τ (fun l m => Polynomial.X * v l m) l m z) ⊆
      ↑(h₁.1.toFinset.image e) := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := hsuppImg ht
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, by simpa using hs, rfl⟩)
  calc (∑ᶠ s, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v l m
          (z - 1) s)
      = ∑ s ∈ h₁.1.toFinset, ordinaryFourierSolutionRawTerm bulkDegree exponent character
          b deg B cor τ v l m (z - 1) s := by
        apply finsum_eq_sum_of_support_subset
        simp [Set.Finite.coe_toFinset]
    _ = ∑ t ∈ h₁.1.toFinset.image e, ordinaryFourierSolutionRawTerm bulkDegree exponent
          character b deg B cor τ (fun l m => Polynomial.X * v l m) l m z t := by
        rw [Finset.sum_image heinj.injOn]
        exact Finset.sum_congr rfl fun s _ => (hterm s).symm
    _ = ∑ᶠ t, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ
          (fun l m => Polynomial.X * v l m) l m z t :=
        (finsum_eq_sum_of_support_subset _ hsupp).symm

end HodgeAtoms
