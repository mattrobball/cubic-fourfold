module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme

public section

noncomputable section

open AlgebraicGeometry

namespace HodgeAtoms

@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.twisting_sheaf.basic_open_sections.fraction_surjective.glue_fractions"]
theorem glueFractions
    {A : Type*} [CommRing A] (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
    (n : ℤ) {m : ℕ} {f : A} (_hm : 0 < m) (_hf : f ∈ 𝒜 m)
    {N M R : ℕ} (e : Fin N → ℕ) (_he : ∀ i, 0 < e i)
    (hne : ∀ i, 0 ≤ n + (e i : ℤ))
    (h b : Fin N → A) (hh : ∀ i, h i ∈ 𝒜 (e i))
    (hb : ∀ i, b i ∈ 𝒜 (Int.toNat (n + (e i : ℤ))))
    (hcompat : ∀ i j, (h i * h j) ^ M * (b i * h j - b j * h i) = 0)
    (hnR : 0 ≤ n + (R * m : ℕ)) (c : Fin N → A)
    (hc : ∀ i,
      ((M + 1) * e i ≤ R * m → c i ∈ 𝒜 (R * m - (M + 1) * e i)) ∧
      (R * m < (M + 1) * e i → c i = 0))
    (hrep : f ^ R = ∑ i, c i * h i ^ (M + 1)) :
    let a : A := ∑ i, c i * b i * h i ^ M
    a ∈ 𝒜 (Int.toNat (n + (R * m : ℕ))) ∧
      (∀ j, a * h j ^ (M + 1) = f ^ R * b j * h j ^ M) ∧
      (∀ j (y : ProjectiveSpectrum 𝒜)
        (hf_y : f ∉ y.asHomogeneousIdeal) (hh_y : h j ∉ y.asHomogeneousIdeal),
        (Localization.mk a ⟨f ^ R, by
          intro hfR
          exact hf_y (y.isPrime.mem_of_pow_mem _ hfR)⟩ :
            Localization (y.asHomogeneousIdeal.toIdeal.primeCompl)) =
          Localization.mk (b j) ⟨h j, hh_y⟩) := by
  classical
  dsimp only
  let a : A := ∑ i, c i * b i * h i ^ M
  have hterm : ∀ i, c i * b i * h i ^ M ∈ 𝒜 (Int.toNat (n + (R * m : ℕ))) := by
    intro i
    by_cases hi : (M + 1) * e i ≤ R * m
    · have hpow : h i ^ M ∈ 𝒜 (M * e i) := by
        simpa [Nat.mul_comm] using SetLike.pow_mem_graded M (hh i)
      have hmul : c i * b i * h i ^ M ∈
          𝒜 ((R * m - (M + 1) * e i) + Int.toNat (n + (e i : ℤ)) + M * e i) :=
        SetLike.mul_mem_graded (SetLike.mul_mem_graded ((hc i).1 hi) (hb i)) hpow
      have hdeg : (R * m - (M + 1) * e i) + Int.toNat (n + (e i : ℤ)) + M * e i =
          Int.toNat (n + (R * m : ℕ)) := by
        apply (Nat.cast_inj (R := ℤ)).mp
        have hcast_i : ((Int.toNat (n + (e i : ℤ)) : ℕ) : ℤ) = n + (e i : ℤ) :=
          Int.toNat_of_nonneg (hne i)
        have hnR' : 0 ≤ n + (R : ℤ) * (m : ℤ) := by
          simpa only [Nat.cast_mul] using hnR
        have hcast_R : ((Int.toNat (n + (R : ℤ) * (m : ℤ)) : ℕ) : ℤ) =
            n + (R : ℤ) * (m : ℤ) := Int.toNat_of_nonneg hnR'
        push_cast
        rw [hcast_i, hcast_R]
        rw [Nat.cast_sub hi]
        rw [Nat.succ_mul]
        omega
      simpa only [hdeg] using hmul
    · have hzero : c i = 0 := (hc i).2 (by omega)
      simp [hzero]
  have ha : a ∈ 𝒜 (Int.toNat (n + (R * m : ℕ))) := by
    dsimp [a]
    exact Submodule.sum_mem _ fun i _ => hterm i
  have hmain : ∀ j, a * h j ^ (M + 1) = f ^ R * b j * h j ^ M := by
    intro j
    calc
      a * h j ^ (M + 1) =
          ∑ i, (c i * b i * h i ^ M) * h j ^ (M + 1) := by
            simp [a, Finset.sum_mul]
      _ = ∑ i, (c i * h i ^ (M + 1)) * (b j * h j ^ M) := by
            apply Finset.sum_congr rfl
            intro i _
            have hswap : (h i * h j) ^ M * (b i * h j) =
                (h i * h j) ^ M * (b j * h i) := by
              rw [← sub_eq_zero, ← mul_sub]
              exact hcompat i j
            simpa [pow_succ, mul_pow, mul_assoc, mul_left_comm, mul_comm] using
              congrArg (fun z : A => c i * z) hswap
      _ = (∑ i, c i * h i ^ (M + 1)) * (b j * h j ^ M) := by
            rw [Finset.sum_mul]
      _ = f ^ R * b j * h j ^ M := by rw [← hrep]; simp [mul_assoc]
  refine ⟨ha, hmain, ?_⟩
  intro j y hf_y hh_y
  change h j ∉ y.asHomogeneousIdeal.toIdeal at hh_y
  rw [Localization.mk_eq_mk_iff, Localization.r_eq_r']
  simp only [Localization.r', Subtype.exists, exists_prop, Con.rel_mk]
  refine ⟨h j ^ M, ?_, ?_⟩
  · change h j ^ M ∉ y.asHomogeneousIdeal.toIdeal
    intro hjpow
    exact hh_y (y.isPrime.mem_of_pow_mem _ hjpow)
  · simpa [a, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hmain j

end HodgeAtoms

end
