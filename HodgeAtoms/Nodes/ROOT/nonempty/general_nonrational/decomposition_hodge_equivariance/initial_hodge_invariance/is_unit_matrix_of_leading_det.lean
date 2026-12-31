module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public noncomputable section

namespace HodgeAtoms

/-- A matrix over the Laurent series ring whose entries have bounded orders
and whose leading-coefficient matrix has nonzero constant determinant is a
unit: the determinant has leading coefficient that constant at the total
order, hence is a monomial unit times a power-series unit. -/
theorem isUnit_matrix_of_leading_det {K : Type} [Fintype K] [DecidableEq K]
    (Ψ : Matrix K K (LaurentSeries (Polynomial ℂ)))
    (e : K → ℤ) (L : Matrix K K (Polynomial ℂ)) (d : ℂ) (hd : d ≠ 0)
    (hmin : ∀ (a j : K) (k : ℤ), k < e j → (Ψ a j).coeff k = 0)
    (hlead : ∀ a j, (Ψ a j).coeff (e j) = L a j)
    (hdet : L.det = Polynomial.C d) :
    IsUnit Ψ := by
  have hprod_min : ∀ (σ : Equiv.Perm K) (s : Finset K) (k : ℤ),
      k < ∑ j ∈ s, e j → (∏ j ∈ s, Ψ (σ j) j).coeff k = 0 := by
    intro σ s
    induction s using Finset.induction with
    | empty =>
      intro k hk
      simp only [Finset.sum_empty] at hk
      rw [Finset.prod_empty, HahnSeries.coeff_one, if_neg (ne_of_lt hk)]
    | insert a s has ih =>
      intro k hk
      rw [Finset.sum_insert has] at hk
      rw [Finset.prod_insert has, HahnSeries.coeff_mul]
      apply Finset.sum_eq_zero
      intro ij hij
      rw [Finset.mem_antidiagonal] at hij
      obtain ⟨-, -, hsum⟩ := hij
      by_cases h1 : ij.1 < e a
      · rw [hmin (σ a) a ij.1 h1, zero_mul]
      · have hlt : ij.2 < ∑ j ∈ s, e j := by omega
        rw [ih ij.2 hlt, mul_zero]
  have hprod_lead : ∀ (σ : Equiv.Perm K) (s : Finset K),
      (∏ j ∈ s, Ψ (σ j) j).coeff (∑ j ∈ s, e j) =
        ∏ j ∈ s, (Ψ (σ j) j).coeff (e j) := by
    intro σ s
    induction s using Finset.induction with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.prod_insert has, HahnSeries.coeff_mul]
      refine (Finset.sum_eq_single (e a, ∑ j ∈ s, e j) ?_ ?_).trans ?_
      · intro ij hij hne
        rw [Finset.mem_antidiagonal] at hij
        obtain ⟨-, -, hsum⟩ := hij
        by_cases h1 : ij.1 < e a
        · rw [hmin (σ a) a ij.1 h1, zero_mul]
        · by_cases h1' : e a < ij.1
          · have hlt : ij.2 < ∑ j ∈ s, e j := by omega
            rw [hprod_min σ s ij.2 hlt, mul_zero]
          · exfalso
            apply hne
            have e1 : ij.1 = e a := by omega
            have e2 : ij.2 = ∑ j ∈ s, e j := by omega
            exact Prod.ext e1 e2
      · intro hnotmem
        by_cases hf : (Ψ (σ a) a).coeff (e a) = 0
        · rw [hf, zero_mul]
        · by_cases hP : (∏ j ∈ s, Ψ (σ j) j).coeff (∑ j ∈ s, e j) = 0
          · rw [hP, mul_zero]
          · exfalso
            apply hnotmem
            simp only [Finset.mem_antidiagonal, HahnSeries.mem_support]
            exact ⟨hf, hP, by simp⟩
      · rw [ih, Finset.prod_insert has]
  have hdet_min : ∀ k : ℤ, k < ∑ j, e j → Ψ.det.coeff k = 0 := by
    intro k hk
    rw [Matrix.det_apply, HahnSeries.coeff_sum]
    apply Finset.sum_eq_zero
    intro σ _
    rw [Units.smul_def, HahnSeries.coeff_smul, hprod_min σ Finset.univ k hk, smul_zero]
  have hdet_lead : Ψ.det.coeff (∑ j, e j) = Polynomial.C d := by
    have h1 : ∀ σ : Equiv.Perm K, (σ.sign • ∏ i, Ψ (σ i) i).coeff (∑ j, e j) =
        σ.sign • ∏ i, L (σ i) i := by
      intro σ
      rw [Units.smul_def, HahnSeries.coeff_smul, Units.smul_def, hprod_lead σ Finset.univ]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [hlead]
    rw [← hdet, Matrix.det_apply, Matrix.det_apply, HahnSeries.coeff_sum]
    exact Finset.sum_congr rfl fun σ _ => h1 σ
  rw [Matrix.isUnit_iff_isUnit_det]
  set E := ∑ j, e j with hE
  have hdet0 : Ψ.det.coeff E = Polynomial.C d := hdet_lead
  set u : LaurentSeries (Polynomial ℂ) :=
    HahnSeries.single (-E) (Polynomial.C d⁻¹) * Ψ.det with hu
  have hu0 : u.coeff 0 = 1 := by
    rw [hu, HahnSeries.coeff_single_mul]
    simp [hdet0, ← map_mul, inv_mul_cancel₀ hd]
  have humin : ∀ k < 0, u.coeff k = 0 := by
    intro k hk
    rw [hu, HahnSeries.coeff_single_mul]
    have hlt : k - -E < E := by omega
    rw [hdet_min _ hlt, mul_zero]
  have hu_eq : u = HahnSeries.ofPowerSeries ℤ (Polynomial ℂ)
      (PowerSeries.mk fun n : ℕ => u.coeff n) := by
    ext k
    by_cases hk : ∃ n : ℕ, (n : ℤ) = k
    · obtain ⟨n, rfl⟩ := hk
      rw [HahnSeries.ofPowerSeries_apply_coeff]
      simp only [PowerSeries.coeff_mk]
    · have hk0 : k < 0 := by
        by_contra h
        exact hk ⟨k.toNat, Int.toNat_of_nonneg (le_of_not_gt h)⟩
      have hmem : k ∉ Set.range (Nat.castOrderEmbedding (α := ℤ)) := by
        rintro ⟨n, hn⟩
        exact hk ⟨n, by simpa using hn⟩
      rw [humin k hk0, HahnSeries.ofPowerSeries_apply,
        HahnSeries.embDomain_of_notMem_range hmem]
  have hu_unit : IsUnit u := by
    rw [hu_eq]
    apply IsUnit.map (HahnSeries.ofPowerSeries ℤ (Polynomial ℂ))
    rw [PowerSeries.isUnit_iff_constantCoeff,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, Nat.cast_zero, hu0]
    exact isUnit_one
  have hsingle : IsUnit (HahnSeries.single E (Polynomial.C d)) := by
    refine ⟨⟨HahnSeries.single E (Polynomial.C d),
      HahnSeries.single (-E) (Polynomial.C d⁻¹), ?_, ?_⟩, rfl⟩
    · rw [HahnSeries.single_mul_single]
      simp [← map_mul, mul_inv_cancel₀ hd]
    · rw [HahnSeries.single_mul_single]
      simp [← map_mul, inv_mul_cancel₀ hd]
  have hdet_eq : Ψ.det = HahnSeries.single E (Polynomial.C d) * u := by
    rw [hu, ← mul_assoc, HahnSeries.single_mul_single]
    simp [← map_mul, mul_inv_cancel₀ hd]
  rw [hdet_eq]
  exact hsingle.mul hu_unit

end HodgeAtoms
