module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.supercomm
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_evaluation.api

public section

open scoped Classical TensorProduct

namespace HodgeAtoms

open QRR

variable {Γ J Lam : Type} [AddCommMonoid Γ] [LinearOrder J] [AddCommGroup Lam]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (Eff : AddSubmonoid Lam)
    (hEff : ∀ x ∈ effMonomialCone (BW := J) Eff, {fs : List (Lam × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ effMonomialCone (BW := J) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (coord : Γ →+ Lam)

section StageEvaluationAux

private theorem bulkCrossExp_zero_left (m : J →₀ ℕ) : bulkCrossExp degx (0 : J →₀ ℕ) m = 0 := by
  rw [bulkCrossExp_def, Finsupp.sum_zero_index]

private theorem bulkCrossExp_zero_right (m : J →₀ ℕ) : bulkCrossExp degx m (0 : J →₀ ℕ) = 0 := by
  rw [bulkCrossExp_def]
  simp [Finsupp.sum_zero_index, Finsupp.sum]

private theorem bulkProdSign_zero_left (l : Lam) (y : Lam × (J →₀ ℕ)) :
    bulkProdSign degx (l, 0) y = 1 := by
  rw [bulkProdSign_eq, bulkCrossExp_zero_left, pow_zero]

private theorem bulkProdSign_zero_right (l : Lam) (y : Lam × (J →₀ ℕ)) :
    bulkProdSign degx y (l, 0) = 1 := by
  rw [bulkProdSign_eq, bulkCrossExp_zero_right, pow_zero]

private theorem not_odd_of_even {n : ℤ} (h : Even n) : ¬ Odd n := by
  obtain ⟨k, hk⟩ := h
  rintro ⟨t, ht⟩
  omega

private theorem bulkProdSign_even_left (j : J) (hj : Even (degx j)) (y : Lam × (J →₀ ℕ)) :
    bulkProdSign degx (0, Finsupp.single j 1) y = 1 := by
  rw [bulkProdSign_eq]
  have hsum : bulkCrossExp degx (Finsupp.single j 1) y.2 = 0 := by
    rw [bulkCrossExp_def, Finsupp.sum_single_index (by simp), one_mul,
      show (fun (k : J) (nk : ℕ) => if Odd (degx j) ∧ Odd (degx k) ∧ k < j then nk else 0) = fun _ _ => 0 from
        funext fun k => funext fun nk => ite_eq_right (fun hc => not_odd_of_even hj hc.1)]
    simp [Finsupp.sum]
  rw [hsum, pow_zero]

private theorem bulkProdSign_even_right (j : J) (hj : Even (degx j)) (x : Lam × (J →₀ ℕ)) :
    bulkProdSign degx x (0, Finsupp.single j 1) = 1 := by
  rw [bulkProdSign_eq]
  have hinner : ∀ j' : J, (Finsupp.single j 1).sum
      (fun k nk => if Odd (degx j') ∧ Odd (degx k) ∧ k < j' then nk else 0) = 0 := by
    intro j'
    rw [Finsupp.sum_single_index (by simp)]
    exact ite_eq_right (fun h => not_odd_of_even hj h.2.1)
  have hsum : bulkCrossExp degx x.2 (Finsupp.single j 1) = 0 := by
    rw [bulkCrossExp_def]
    simp only [hinner, mul_zero]
    simp [Finsupp.sum]
  rw [hsum, pow_zero]

private theorem twistSeries_eq_familySeries
    (u : TwistSeries (familyTwist degx (effMonomialCone (BW := J) Eff) hEff)) :
    u = familySeries degx (effMonomialCone (BW := J) Eff) hEff (fun s => u.coeff s) := by
  refine TwistSeries.ext_of_mem fun s hK hg => ?_
  have hF : ∀ s' : Lam × (J →₀ ℕ), s' ∉ effMonomialCone (BW := J) Eff → u.coeff s' = 0 :=
    fun s' hs' => u.coeff_eq_zero s' (fun h =>
      hs' (familyTwist_mem_K degx (effMonomialCone (BW := J) Eff) hEff s' |>.mp h.1))
  rw [familySeries_coeff_eq degx (effMonomialCone (BW := J) Eff) hEff _ hF s
    (familyTwist_good degx (effMonomialCone (BW := J) Eff) hEff s |>.mp hg)]

private theorem zero_family_mem_A (l : Lam) (hl : l ∈ Eff) :
    (l, 0) ∈ effMonomialCone (BW := J) Eff :=
  mem_effMonomialCone.mpr hl

private theorem single_family_mem_A (j : J) :
    (0, Finsupp.single j 1) ∈ effMonomialCone (BW := J) Eff :=
  mem_effMonomialCone.mpr Eff.zero_mem

private theorem zero_family_support (l : Lam) (hl : l ∈ Eff) :
    (∀ s : Lam × (J →₀ ℕ), s ∉ effMonomialCone (BW := J) Eff → (if s = (l, 0) then (1 : ℂ) else 0) = 0) := by
  intro s hs
  have hne : s ≠ (l, 0) := fun h => hs (h.symm ▸ zero_family_mem_A Eff l hl)
  exact ite_eq_right hne

private theorem single_family_support (j : J) :
    (∀ s : Lam × (J →₀ ℕ), s ∉ effMonomialCone (BW := J) Eff →
      (if s = (0, Finsupp.single j 1) then (1 : ℂ) else 0) = 0) := by
  intro s hs
  have hne : s ≠ (0, Finsupp.single j 1) := fun h => hs (h.symm ▸ single_family_mem_A Eff j)
  exact ite_eq_right hne

private theorem series_value_support
    (u : TwistSeries (familyTwist degx (effMonomialCone (BW := J) Eff) hEff)) :
    (∀ s : Lam × (J →₀ ℕ), s ∉ effMonomialCone (BW := J) Eff → (fun s => u.coeff s) s = 0) := by
  intro s hs
  exact u.coeff_eq_zero s (fun h =>
    hs (familyTwist_mem_K degx (effMonomialCone (BW := J) Eff) hEff s |>.mp h.1))

private theorem bulkFamilyProd_single_left (l : Lam) (H : Lam × (J →₀ ℕ) → ℂ)
    (s : Lam × (J →₀ ℕ)) :
    bulkFamilyProd degx (fun u => if u = (l, 0) then 1 else 0) H s = H (s.1 - l, s.2) := by
  classical
  rw [bulkFamilyProd_def]
  rw [finsum_eq_sum_of_support_subset (s := {((l, 0), (s.1 - l, s.2))}) _ ?_]
  · simp only [Finset.sum_singleton]
    have hsum : (l, 0) + (s.1 - l, s.2) = s := by
      exact Prod.ext (by show l + (s.1 - l) = s.1; exact add_sub_cancel _ _)
        (by show (0 : J →₀ ℕ) + s.2 = s.2; exact zero_add _)
    rw [ite_eq_left hsum, bulkProdSign_zero_left]
    simp
  · intro p hp
    by_cases hsum : p.1 + p.2 = s
    · have hp1 : p.1 = (l, 0) := by
        by_contra hne
        refine hp (by simp only [ite_eq_left hsum, ite_eq_right hne, mul_zero, zero_mul])
      have hp2 : p.2 = (s.1 - l, s.2) := by
        have h1 : l + p.2.1 = s.1 := by
          have h := congrArg Prod.fst hsum
          rw [hp1, Prod.fst_add] at h
          simpa using h
        have h2 : p.2.2 = s.2 := by
          have h := congrArg Prod.snd hsum
          rw [hp1, Prod.snd_add] at h
          simpa using h
        exact Prod.ext (eq_sub_of_add_eq' h1) h2
      rw [Finset.mem_coe, Finset.mem_singleton]
      exact Prod.ext hp1 hp2
    · exfalso
      exact hp (by simp only [ite_eq_right hsum])

private theorem bulkFamilyProd_single_right (l : Lam) (H : Lam × (J →₀ ℕ) → ℂ)
    (s : Lam × (J →₀ ℕ)) :
    bulkFamilyProd degx H (fun u => if u = (l, 0) then 1 else 0) s = H (s.1 - l, s.2) := by
  classical
  rw [bulkFamilyProd_def]
  rw [finsum_eq_sum_of_support_subset (s := {((s.1 - l, s.2), (l, 0))}) _ ?_]
  · simp only [Finset.sum_singleton]
    have hsum : (s.1 - l, s.2) + (l, 0) = s := by
      exact Prod.ext (by show s.1 - l + l = s.1; exact sub_add_cancel _ _)
        (by show s.2 + (0 : J →₀ ℕ) = s.2; exact add_zero _)
    rw [ite_eq_left hsum, bulkProdSign_zero_right]
    simp
  · intro p hp
    by_cases hsum : p.1 + p.2 = s
    · have hp2 : p.2 = (l, 0) := by
        by_contra hne
        refine hp (by simp only [ite_eq_left hsum, ite_eq_right hne, mul_zero])
      have hp1 : p.1 = (s.1 - l, s.2) := by
        have h1 : p.1.1 + l = s.1 := by
          have h := congrArg Prod.fst hsum
          rw [hp2, Prod.fst_add] at h
          simpa using h
        have h2 : p.1.2 = s.2 := by
          have h := congrArg Prod.snd hsum
          rw [hp2, Prod.snd_add] at h
          simpa using h
        exact Prod.ext (by rw [← h1]; abel) h2
      rw [Finset.mem_coe, Finset.mem_singleton]
      exact Prod.ext hp1 hp2
    · exfalso
      exact hp (by simp only [ite_eq_right hsum])

private theorem add_tsub_cancel_left_finsupp {m : J →₀ ℕ} {j : J} (h : Finsupp.single j 1 ≤ m) :
    Finsupp.single j 1 + (m - Finsupp.single j 1) = m := by
  ext k
  rw [Finsupp.add_apply]
  show Finsupp.single j 1 k + (m k - Finsupp.single j 1 k) = m k
  by_cases hk : k = j
  · rw [hk, Finsupp.single_eq_same]
    have h1 : (1 : ℕ) ≤ m j := Finsupp.single_le_iff.mp h
    omega
  · rw [Finsupp.single_eq_of_ne hk]
    omega

private theorem bulkFamilyProd_even_left (j : J) (hj : Even (degx j))
    (H : Lam × (J →₀ ℕ) → ℂ) (s : Lam × (J →₀ ℕ)) :
    bulkFamilyProd degx (fun u => if u = (0, Finsupp.single j 1) then 1 else 0) H s =
      if 1 ≤ s.2 j then H (s.1, s.2 - Finsupp.single j 1) else 0 := by
  classical
  rw [bulkFamilyProd_def]
  by_cases hle : 1 ≤ s.2 j
  · rw [ite_eq_left hle]
    rw [finsum_eq_sum_of_support_subset (s :=
      {((0, Finsupp.single j 1), (s.1, s.2 - Finsupp.single j 1))}) _ ?_]
    · simp only [Finset.sum_singleton]
      have hsingle : Finsupp.single j (1 : ℕ) ≤ s.2 := Finsupp.single_le_iff.mpr hle
      have hsum : (0, Finsupp.single j 1) + (s.1, s.2 - Finsupp.single j 1) = s := by
        exact Prod.ext (by exact zero_add _)
          (by exact add_tsub_cancel_of_le hsingle)
      rw [ite_eq_left hsum, bulkProdSign_even_left degx j hj (s.1, s.2 - Finsupp.single j 1)]
      simp
    · intro p hp
      by_cases hsum : p.1 + p.2 = s
      · have hp1 : p.1 = (0, Finsupp.single j 1) := by
          by_contra hne
          refine hp (by simp only [ite_eq_left hsum, ite_eq_right hne, mul_zero, zero_mul])
        have hsingle : Finsupp.single j (1 : ℕ) ≤ s.2 := Finsupp.single_le_iff.mpr hle
        have hp2 : p.2 = (s.1, s.2 - Finsupp.single j 1) := by
          have h1 : p.2.1 = s.1 := by
            have h := congrArg Prod.fst hsum
            rw [hp1, Prod.fst_add] at h
            simpa using h
          have h2 : p.2.2 = s.2 - Finsupp.single j 1 := by
            have h3 : Finsupp.single j 1 + p.2.2 = s.2 := by
              have h := congrArg Prod.snd hsum
              rw [hp1, Prod.snd_add] at h
              simpa using h
            rw [← h3, add_tsub_cancel_left]
          exact Prod.ext h1 h2
        rw [Finset.mem_coe, Finset.mem_singleton]
        exact Prod.ext hp1 hp2
      · exfalso
        exact hp (by simp only [ite_eq_right hsum])
  · rw [ite_eq_right hle]
    rw [finsum_eq_sum_of_support_subset (s := ∅) _ ?_, Finset.sum_empty]
    intro p hp
    exfalso
    refine hp ?_
    by_cases hsum : p.1 + p.2 = s
    · by_cases hp1 : p.1 = (0, Finsupp.single j 1)
      · exfalso
        have h3 : Finsupp.single j (1 : ℕ) + p.2.2 = s.2 := by
          have h := congrArg Prod.snd hsum
          rw [hp1, Prod.snd_add] at h
          simpa using h
        have h4 : (1 : ℕ) ≤ s.2 j := by
          rw [← h3]
          simp only [Finsupp.add_apply, Finsupp.single_eq_same]
          omega
        exact hle h4
      · simp only [ite_eq_left hsum, ite_eq_right hp1, mul_zero, zero_mul]
    · simp only [ite_eq_right hsum]

private theorem bulkFamilyProd_even_right (j : J) (hj : Even (degx j))
    (H : Lam × (J →₀ ℕ) → ℂ) (s : Lam × (J →₀ ℕ)) :
    bulkFamilyProd degx H (fun u => if u = (0, Finsupp.single j 1) then 1 else 0) s =
      if 1 ≤ s.2 j then H (s.1, s.2 - Finsupp.single j 1) else 0 := by
  classical
  rw [bulkFamilyProd_def]
  by_cases hle : 1 ≤ s.2 j
  · rw [ite_eq_left hle]
    rw [finsum_eq_sum_of_support_subset (s :=
      {((s.1, s.2 - Finsupp.single j 1), (0, Finsupp.single j 1))}) _ ?_]
    · simp only [Finset.sum_singleton]
      have hsingle : Finsupp.single j (1 : ℕ) ≤ s.2 := Finsupp.single_le_iff.mpr hle
      have hsum : (s.1, s.2 - Finsupp.single j 1) + (0, Finsupp.single j 1) = s := by
        exact Prod.ext (by exact add_zero _)
          (by exact tsub_add_cancel_of_le hsingle)
      rw [ite_eq_left hsum, bulkProdSign_even_right degx j hj (s.1, s.2 - Finsupp.single j 1)]
      simp
    · intro p hp
      by_cases hsum : p.1 + p.2 = s
      · have hp2 : p.2 = (0, Finsupp.single j 1) := by
          by_contra hne
          refine hp (by simp only [ite_eq_left hsum, ite_eq_right hne, mul_zero])
        have hsingle : Finsupp.single j (1 : ℕ) ≤ s.2 := Finsupp.single_le_iff.mpr hle
        have hp1 : p.1 = (s.1, s.2 - Finsupp.single j 1) := by
          have h1 : p.1.1 = s.1 := by
            have h := congrArg Prod.fst hsum
            rw [hp2, Prod.fst_add] at h
            simpa using h
          have h2 : p.1.2 = s.2 - Finsupp.single j 1 := by
            have h3 : p.1.2 + Finsupp.single j 1 = s.2 := by
              have h := congrArg Prod.snd hsum
              rw [hp2, Prod.snd_add] at h
              simpa using h
            rw [← h3, add_tsub_cancel_right]
          exact Prod.ext h1 h2
        rw [Finset.mem_coe, Finset.mem_singleton]
        exact Prod.ext hp1 hp2
      · exfalso
        exact hp (by simp only [ite_eq_right hsum])
  · rw [ite_eq_right hle]
    rw [finsum_eq_sum_of_support_subset (s := ∅) _ ?_, Finset.sum_empty]
    intro p hp
    exfalso
    refine hp ?_
    by_cases hsum : p.1 + p.2 = s
    · by_cases hp2 : p.2 = (0, Finsupp.single j 1)
      · exfalso
        have h3 : p.1.2 + Finsupp.single j (1 : ℕ) = s.2 := by
          have h := congrArg Prod.snd hsum
          rw [hp2, Prod.snd_add] at h
          simpa using h
        have h4 : (1 : ℕ) ≤ s.2 j := by
          rw [← h3]
          simp only [Finsupp.add_apply, Finsupp.single_eq_same]
          omega
        exact hle h4
      · simp only [ite_eq_left hsum, ite_eq_right hp2, mul_zero]
    · simp only [ite_eq_right hsum]

private theorem zero_family_comm (l : Lam) (hl : l ∈ Eff)
    (u : TwistSeries (familyTwist degx (effMonomialCone (BW := J) Eff) hEff)) :
    familySeries degx (effMonomialCone (BW := J) Eff) hEff (fun s => if s = (l, 0) then 1 else 0) * u =
      u * familySeries degx (effMonomialCone (BW := J) Eff) hEff (fun s => if s = (l, 0) then 1 else 0) := by
  conv_lhs => rw [twistSeries_eq_familySeries degx Eff hEff u]
  conv_rhs => rw [twistSeries_eq_familySeries degx Eff hEff u]
  rw [familySeries_mul degx (effMonomialCone (BW := J) Eff) hEff _ _ (zero_family_support Eff l hl)
      (series_value_support degx Eff hEff u),
    familySeries_mul degx (effMonomialCone (BW := J) Eff) hEff _ _ (series_value_support degx Eff hEff u)
      (zero_family_support Eff l hl)]
  refine congrArg (familySeries degx (effMonomialCone (BW := J) Eff) hEff) (funext fun s => ?_)
  rw [bulkFamilyProd_single_left degx l (fun s => u.coeff s) s,
    bulkFamilyProd_single_right degx l (fun s => u.coeff s) s]

private theorem even_family_comm (j : J) (hj : Even (degx j))
    (u : TwistSeries (familyTwist degx (effMonomialCone (BW := J) Eff) hEff)) :
    familySeries degx (effMonomialCone (BW := J) Eff) hEff (fun s => if s = (0, Finsupp.single j 1) then 1 else 0) *
        u =
      u * familySeries degx (effMonomialCone (BW := J) Eff) hEff (fun s => if s = (0, Finsupp.single j 1) then 1 else 0) := by
  conv_lhs => rw [twistSeries_eq_familySeries degx Eff hEff u]
  conv_rhs => rw [twistSeries_eq_familySeries degx Eff hEff u]
  rw [familySeries_mul degx (effMonomialCone (BW := J) Eff) hEff _ _ (single_family_support Eff j)
      (series_value_support degx Eff hEff u),
    familySeries_mul degx (effMonomialCone (BW := J) Eff) hEff _ _ (series_value_support degx Eff hEff u)
      (single_family_support Eff j)]
  refine congrArg (familySeries degx (effMonomialCone (BW := J) Eff) hEff) (funext fun s => ?_)
  rw [bulkFamilyProd_even_left degx j hj (fun s => u.coeff s) s,
    bulkFamilyProd_even_right degx j hj (fun s => u.coeff s) s]

private theorem c_comm (u v : TwistSeries (familyTwist degx (effMonomialCone (BW := J) Eff) hEff))
    (h : u * v = v * u) :
    Commute (LaurentPolynomial.C u) (LaurentPolynomial.C v) := by
  show LaurentPolynomial.C u * LaurentPolynomial.C v = LaurentPolynomial.C v * LaurentPolynomial.C u
  rw [← map_mul, ← map_mul, h]

private theorem comm_C_zero (l : Lam) (hl : l ∈ Eff)
    (b : LaurentPolynomial (TwistSeries (familyTwist degx (effMonomialCone (BW := J) Eff) hEff))) :
    Commute (LaurentPolynomial.C (familySeries degx (effMonomialCone (BW := J) Eff) hEff
      (fun s => if s = (l, 0) then 1 else 0))) b := by
  induction b using AddMonoidAlgebra.induction with
  | zero => exact Commute.zero_right _
  | single_add m r x _hr _hrr ih =>
    rw [LaurentPolynomial.single_eq_C_mul_T]
    exact ((c_comm degx Eff hEff _ _ (zero_family_comm degx Eff hEff l hl r)).mul_right
      (Commute.symm (LaurentPolynomial.commute_T m _))).add_right ih

private theorem comm_C_even (j : J) (hj : Even (degx j))
    (b : LaurentPolynomial (TwistSeries (familyTwist degx (effMonomialCone (BW := J) Eff) hEff))) :
    Commute (LaurentPolynomial.C (familySeries degx (effMonomialCone (BW := J) Eff) hEff
      (fun s => if s = (0, Finsupp.single j 1) then 1 else 0))) b := by
  induction b using AddMonoidAlgebra.induction with
  | zero => exact Commute.zero_right _
  | single_add m r x _hr _hrr ih =>
    rw [LaurentPolynomial.single_eq_C_mul_T]
    exact ((c_comm degx Eff hEff _ _ (even_family_comm degx Eff hEff j hj r)).mul_right
      (Commute.symm (LaurentPolynomial.commute_T m _))).add_right ih

private noncomputable def ptFam (y : Lam × (J →₀ ℕ)) : Lam × (J →₀ ℕ) → ℂ := fun s => if s = y then 1 else 0

private theorem ptFam_self (y : Lam × (J →₀ ℕ)) : ptFam y y = 1 := if_pos rfl

private theorem ptFam_of_ne {y s : Lam × (J →₀ ℕ)} (h : s ≠ y) : ptFam y s = 0 := if_neg h

private theorem indicator_support_general (y : Lam × (J →₀ ℕ))
    (hy : y ∈ effMonomialCone (BW := J) Eff) (s : Lam × (J →₀ ℕ))
    (hs : s ∉ effMonomialCone (BW := J) Eff) :
    ptFam y s = 0 :=
  ptFam_of_ne (fun h => hs (h ▸ hy))

private theorem bulkFamilyProdList_indicator (ys : List (Lam × (J →₀ ℕ)))
    (t : Lam × (J →₀ ℕ)) :
    bulkFamilyProdList degx
      (ys.map ptFam) t ≠ 0 →
      t = ys.sum := by
  induction ys generalizing t with
  | nil =>
    rw [List.map_nil, bulkFamilyProdList_nil]
    intro h
    by_contra hne
    exact h (if_neg hne)
  | cons y ys ih =>
    intro h
    rw [List.map_cons, bulkFamilyProdList_cons, bulkFamilyProd_def] at h
    have hterm : ¬ ∀ p : (Lam × (J →₀ ℕ)) × (Lam × (J →₀ ℕ)),
        (if p.1 + p.2 = t then (bulkProdSign degx p.1 p.2 : ℂ) *
          ptFam y p.1 *
          bulkFamilyProdList degx
            (ys.map ptFam) p.2
        else 0) = 0 := by
      intro hall
      exact h (finsum_eq_zero_of_forall_eq_zero hall)
    obtain ⟨p, hp⟩ := not_forall.mp hterm
    by_cases hsum : p.1 + p.2 = t
    · rw [if_pos hsum] at hp
      by_cases hy : p.1 = y
      · rw [hy, ptFam_self, mul_one] at hp
        have hp2 : bulkFamilyProdList degx
            (ys.map ptFam) p.2 ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hp
          exact hp rfl
        have hy2 := ih p.2 hp2
        rw [hy, hy2] at hsum
        rw [List.sum_cons]
        exact hsum.symm
      · rw [ptFam_of_ne hy, mul_zero, zero_mul] at hp
        exact (hp rfl).elim
    · rw [if_neg hsum] at hp
      exact (hp rfl).elim

private theorem familySeries_prod_indicator_support (ys : List (Lam × (J →₀ ℕ)))
    (hys : ∀ y ∈ ys, y ∈ effMonomialCone (BW := J) Eff) (t : Lam × (J →₀ ℕ)) :
    ((ys.map (fun y => familySeries degx (effMonomialCone (BW := J) Eff) hEff
        (ptFam y))).prod.coeff t) ≠ 0 →
      t = ys.sum := by
  intro h
  have hF : ∀ F ∈ ys.map ptFam, ∀ s,
      s ∉ effMonomialCone (BW := J) Eff → F s = 0 := by
    rintro F hF s hs
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hF
    exact indicator_support_general Eff y (hys y hy) s hs
  have hmap : ys.map (fun y => familySeries degx (effMonomialCone (BW := J) Eff) hEff
      (ptFam y)) = (ys.map ptFam).map (familySeries degx (effMonomialCone (BW := J) Eff) hEff) := by
    rw [List.map_map]
    rfl
  rw [hmap, familySeries_prodList degx (effMonomialCone (BW := J) Eff) hEff _ hF] at h
  by_cases ht : t ∈ (familyTwist degx (effMonomialCone (BW := J) Eff) hEff).K ∧
      (familyTwist degx (effMonomialCone (BW := J) Eff) hEff).good t
  · rw [familySeries_coeff, ite_eq_left ht] at h
    exact bulkFamilyProdList_indicator degx ys t h
  · rw [familySeries_coeff, ite_eq_right ht] at h
    exact absurd h (by simp)

private theorem fam_ptFam_add (l₁ l₂ : Lam) (hl₁ : l₁ ∈ Eff) (hl₂ : l₂ ∈ Eff) :
    familySeries degx (effMonomialCone (BW := J) Eff) hEff (ptFam (l₁ + l₂, (0 : J →₀ ℕ))) =
      familySeries degx (effMonomialCone (BW := J) Eff) hEff (ptFam (l₁, (0 : J →₀ ℕ))) *
        familySeries degx (effMonomialCone (BW := J) Eff) hEff (ptFam (l₂, (0 : J →₀ ℕ))) := by
  have hpt : ptFam (l₁, (0 : J →₀ ℕ)) = fun u => if u = (l₁, 0) then (1 : ℂ) else 0 := rfl
  have hpt' : ptFam (l₂, (0 : J →₀ ℕ)) = fun u => if u = (l₂, 0) then (1 : ℂ) else 0 := rfl
  rw [hpt, hpt',
    familySeries_mul degx (effMonomialCone (BW := J) Eff) hEff _ _ (zero_family_support Eff l₁ hl₁)
      (zero_family_support Eff l₂ hl₂)]
  congr 1
  funext s
  rw [bulkFamilyProd_single_left degx l₁ (fun u => if u = (l₂, 0) then (1 : ℂ) else 0) s]
  show (if s = (l₁ + l₂, (0 : J →₀ ℕ)) then (1 : ℂ) else 0) = _
  by_cases h : s = (l₁ + l₂, (0 : J →₀ ℕ))
  · subst h
    have hc : ((l₁ + l₂, (0 : J →₀ ℕ)).1 - l₁, (l₁ + l₂, (0 : J →₀ ℕ)).2) = (l₂, 0) :=
      Prod.ext (show l₁ + l₂ - l₁ = l₂ by abel) rfl
    rw [if_pos rfl, if_pos hc]
  · rw [ite_eq_right h, ite_eq_right]
    rintro hcp
    apply h
    have h1 : s.1 - l₁ = l₂ := congrArg Prod.fst hcp
    have h2 : s.2 = 0 := congrArg Prod.snd hcp
    exact Prod.ext (by rw [← h1]; abel) h2

private theorem fam_ptFam_zero :
    familySeries degx (effMonomialCone (BW := J) Eff) hEff (ptFam (0, 0)) = 1 :=
  familySeries_one degx (effMonomialCone (BW := J) Eff) hEff

private inductive GAtom (Γ J : Type) [AddCommMonoid Γ] (degx : J → ℤ) where
  | lam (a : ℤ)
  | nov (d : Γ)
  | xvar (j : J)

private noncomputable def GAtom.val {Γ J : Type} [AddCommMonoid Γ] {degx : J → ℤ} :
    GAtom Γ J degx → EulerPoly Γ degx
  | .lam a => eulerPolyMonomial Γ degx a 0
  | .nov d => eulerPolyMonomial Γ degx 0 d
  | .xvar j => eulerPolyVar Γ degx j

private noncomputable def GAtom.bulkPoint {Γ J Lam : Type} [AddCommMonoid Γ] [AddCommGroup Lam]
    [LinearOrder J] {degx : J → ℤ} (coord : Γ →+ Lam) : GAtom Γ J degx → Option (Lam × (J →₀ ℕ))
  | .lam _ => none
  | .nov d => some (coord d, 0)
  | .xvar j => some (0, Finsupp.single j 1)

private noncomputable def GAtom.pointSum {Γ J Lam : Type} [AddCommMonoid Γ] [AddCommGroup Lam]
    [LinearOrder J] {degx : J → ℤ} (coord : Γ →+ Lam) (l : List (GAtom Γ J degx)) :
    Lam × (J →₀ ℕ) :=
  (l.filterMap (GAtom.bulkPoint coord)).sum

private def GAtom.lamSum {Γ J : Type} [AddCommMonoid Γ] {degx : J → ℤ} :
    List (GAtom Γ J degx) → ℤ
  | [] => 0
  | .lam a :: l => a + GAtom.lamSum l
  | .nov _ :: l => GAtom.lamSum l
  | .xvar _ :: l => GAtom.lamSum l

private noncomputable def GAtom.famList {Γ J Lam : Type} [AddCommMonoid Γ] [AddCommGroup Lam]
    [LinearOrder J] {degx : J → ℤ} {Eff : AddSubmonoid Lam}
    (hEff : ∀ x ∈ effMonomialCone (BW := J) Eff, {fs : List (Lam × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ effMonomialCone (BW := J) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (coord : Γ →+ Lam) (l : List (GAtom Γ J degx)) :
    List (TwistSeries (familyTwist degx (effMonomialCone (BW := J) Eff) hEff)) :=
  (l.filterMap (GAtom.bulkPoint coord)).map fun p =>
    familySeries degx (effMonomialCone (BW := J) Eff) hEff (ptFam p)

private noncomputable def GAtom.mval {Γ J : Type} [AddCommMonoid Γ] {degx : J → ℤ}
    (l : List (GAtom Γ J degx)) : EulerPoly Γ degx :=
  (l.map GAtom.val).prod

private theorem pointSum_append {Γ J Lam : Type} [AddCommMonoid Γ] [AddCommGroup Lam]
    [LinearOrder J] {degx : J → ℤ} (coord : Γ →+ Lam) (l l' : List (GAtom Γ J degx)) :
    GAtom.pointSum coord (l ++ l') = GAtom.pointSum coord l + GAtom.pointSum coord l' := by
  show ((l ++ l').filterMap (GAtom.bulkPoint coord)).sum = _
  rw [List.filterMap_append, List.sum_append]
  rfl

private theorem famList_append {Γ J Lam : Type} [AddCommMonoid Γ] [AddCommGroup Lam]
    [LinearOrder J] {degx : J → ℤ} {Eff : AddSubmonoid Lam}
    (hEff : ∀ x ∈ effMonomialCone (BW := J) Eff, {fs : List (Lam × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ effMonomialCone (BW := J) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (coord : Γ →+ Lam) (l l' : List (GAtom Γ J degx)) :
    GAtom.famList hEff coord (l ++ l') =
      GAtom.famList hEff coord l ++ GAtom.famList hEff coord l' := by
  show ((l ++ l').filterMap _).map _ = _
  rw [List.filterMap_append, List.map_append]
  rfl

private theorem lamSum_append {Γ J : Type} [AddCommMonoid Γ] {degx : J → ℤ}
    (l l' : List (GAtom Γ J degx)) :
    GAtom.lamSum (l ++ l') = GAtom.lamSum l + GAtom.lamSum l' := by
  induction l with
  | nil => simp [GAtom.lamSum]
  | cons g l ih => cases g <;> simp [GAtom.lamSum, ih] <;> abel

private theorem mval_append {Γ J : Type} [AddCommMonoid Γ] {degx : J → ℤ}
    (l l' : List (GAtom Γ J degx)) :
    GAtom.mval (l ++ l') = GAtom.mval l * GAtom.mval l' := by
  show ((l ++ l').map GAtom.val).prod = _
  rw [List.map_append, List.prod_append]
  rfl

private theorem list_singles_prod {Γ J Lam : Type} [AddCommMonoid Γ] [AddCommGroup Lam]
    [LinearOrder J] {degx : J → ℤ} {Eff : AddSubmonoid Lam}
    (hEff : ∀ x ∈ effMonomialCone (BW := J) Eff, {fs : List (Lam × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ effMonomialCone (BW := J) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (l : List (LaurentPolynomial (TwistSeries
      (familyTwist degx (effMonomialCone (BW := J) Eff) hEff))))
    (h : ∀ f ∈ l, ∃ a v, f = AddMonoidAlgebra.single a v) :
    ∃ a v, l.prod = AddMonoidAlgebra.single a v := by
  induction l with
  | nil => exact ⟨0, 1, by rw [List.prod_nil]; rfl⟩
  | cons f l ih =>
    obtain ⟨a, v, hfa⟩ := h f List.mem_cons_self
    rw [hfa]
    obtain ⟨a₀, v₀, ha₀⟩ := ih fun g hg => h g (List.mem_cons_of_mem f hg)
    exact ⟨a + a₀, v * v₀, by rw [List.prod_cons, ha₀, AddMonoidAlgebra.single_mul_single]⟩

private theorem gatom_image_single {Γ J Lam : Type} [AddCommMonoid Γ] [AddCommGroup Lam]
    [LinearOrder J] {degx : J → ℤ} {Eff : AddSubmonoid Lam}
    (hEff : ∀ x ∈ effMonomialCone (BW := J) Eff, {fs : List (Lam × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ effMonomialCone (BW := J) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (coord : Γ →+ Lam)
    (f : EulerPoly Γ degx →ₐ[ℂ]
      LaurentPolynomial (TwistSeries (familyTwist degx (effMonomialCone (BW := J) Eff) hEff)))
    (hlam : ∀ a, f (eulerPolyMonomial Γ degx a 0) = LaurentPolynomial.T a)
    (hnov : ∀ d, f (eulerPolyMonomial Γ degx 0 d) =
      LaurentPolynomial.C (familySeries degx (effMonomialCone (BW := J) Eff) hEff
        (ptFam (coord d, 0))))
    (hxvar : ∀ j, f (eulerPolyVar Γ degx j) =
      LaurentPolynomial.C (familySeries degx (effMonomialCone (BW := J) Eff) hEff
        (ptFam (0, Finsupp.single j 1))))
    (g : GAtom Γ J degx) :
    ∃ a v, f (GAtom.val g) = AddMonoidAlgebra.single a v := by
  cases g with
  | lam a =>
    refine ⟨a, 1, ?_⟩
    show f (eulerPolyMonomial Γ degx a 0) = _
    rw [hlam a]
    rfl
  | nov d =>
    refine ⟨0, familySeries degx (effMonomialCone (BW := J) Eff) hEff
      (ptFam (coord d, 0)), ?_⟩
    show f (eulerPolyMonomial Γ degx 0 d) = _
    rw [hnov d, ← LaurentPolynomial.single_eq_C]
  | xvar j =>
    refine ⟨0, familySeries degx (effMonomialCone (BW := J) Eff) hEff
      (ptFam (0, Finsupp.single j 1)), ?_⟩
    show f (eulerPolyVar Γ degx j) = _
    rw [hxvar j, ← LaurentPolynomial.single_eq_C]

private theorem gatom_prod_single {Γ J Lam : Type} [AddCommMonoid Γ] [AddCommGroup Lam]
    [LinearOrder J] {degx : J → ℤ} {Eff : AddSubmonoid Lam}
    (hEff : ∀ x ∈ effMonomialCone (BW := J) Eff, {fs : List (Lam × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ effMonomialCone (BW := J) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (coord : Γ →+ Lam)
    (f : EulerPoly Γ degx →ₐ[ℂ]
      LaurentPolynomial (TwistSeries (familyTwist degx (effMonomialCone (BW := J) Eff) hEff)))
    (hlam : ∀ a, f (eulerPolyMonomial Γ degx a 0) = LaurentPolynomial.T a)
    (hnov : ∀ d, f (eulerPolyMonomial Γ degx 0 d) =
      LaurentPolynomial.C (familySeries degx (effMonomialCone (BW := J) Eff) hEff
        (ptFam (coord d, 0))))
    (hxvar : ∀ j, f (eulerPolyVar Γ degx j) =
      LaurentPolynomial.C (familySeries degx (effMonomialCone (BW := J) Eff) hEff
        (ptFam (0, Finsupp.single j 1))))
    (l : List (GAtom Γ J degx)) :
    f (GAtom.mval l) =
      AddMonoidAlgebra.single (GAtom.lamSum l) ((GAtom.famList hEff coord l).prod) := by
  induction l with
  | nil =>
    show f 1 = AddMonoidAlgebra.single 0 1
    rw [map_one]
    rfl
  | cons g l ih =>
    cases g with
    | lam a =>
      show f (eulerPolyMonomial Γ degx a 0 * GAtom.mval l) = _
      rw [map_mul, hlam a, ih]
      show LaurentPolynomial.T a * _ = _
      rw [show LaurentPolynomial.T a = AddMonoidAlgebra.single (a : ℤ) (1 : TwistSeries
        (familyTwist degx (effMonomialCone (BW := J) Eff) hEff)) from rfl,
        AddMonoidAlgebra.single_mul_single, one_mul]
      rfl
    | nov d =>
      show f (eulerPolyMonomial Γ degx 0 d * GAtom.mval l) = _
      rw [map_mul, hnov d, ← LaurentPolynomial.single_eq_C, ih]
      rw [AddMonoidAlgebra.single_mul_single, zero_add]
      rfl
    | xvar j =>
      show f (eulerPolyVar Γ degx j * GAtom.mval l) = _
      rw [map_mul, hxvar j, ← LaurentPolynomial.single_eq_C, ih]
      rw [AddMonoidAlgebra.single_mul_single, zero_add]
      rfl

end StageEvaluationAux

/-- The total degree of a `ℕ`-valued `Finsupp` is monotone in the pointwise order. -/
private theorem finsupp_sum_le {J : Type*} {t m : J →₀ ℕ} (h : t ≤ m) :
    t.sum (fun j n => n) ≤ m.sum (fun j n => n) := by
  have h1 : t.sum (fun j n => n) = ∑ j ∈ t.support, t j := rfl
  have h2 : m.sum (fun j n => n) = ∑ j ∈ m.support, m j := rfl
  rw [h1, h2]
  have hsub : t.support ⊆ m.support := by
    intro j hj
    rw [Finsupp.mem_support_iff] at hj ⊢
    have hle := Finsupp.le_def.mp h j
    omega
  calc ∑ j ∈ t.support, t j ≤ ∑ j ∈ t.support, m j :=
        Finset.sum_le_sum fun j _ => Finsupp.le_def.mp h j
    _ ≤ ∑ j ∈ m.support, m j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => Nat.zero_le _

/-- The coefficients of a list product of the unit-monomial series vanish unless the
exponent is a sum of the atom points, forcing its first component to be `0` and its
second component to have total degree exactly the length of the list. -/
private theorem fam_single_prod_coeff_ne_zero (degx : J → ℤ)
    (Eff : AddSubmonoid Lam)
    (hEff : ∀ x ∈ effMonomialCone (BW := J) Eff, {fs : List (Lam × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ effMonomialCone (BW := J) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (ℓ : List J) {t : Lam × (J →₀ ℕ)}
    (h : ((ℓ.map (fun j => familySeries degx (effMonomialCone (BW := J) Eff) hEff
        (ptFam (0, Finsupp.single j 1)))).prod).coeff t ≠ 0) :
    t.1 = 0 ∧ t.2.sum (fun j n => n) = ℓ.length := by
  induction ℓ generalizing t with
  | nil =>
    rw [List.map_nil, List.prod_nil] at h
    by_cases ht : t = 0
    · subst ht
      exact ⟨rfl, by simp⟩
    · rw [TwistSeries.coeff_one, if_neg ht] at h
      exact absurd rfl h
  | cons j ℓ ih =>
    rw [List.map_cons, List.prod_cons] at h
    by_cases hK : t ∈ (familyTwist degx (effMonomialCone (BW := J) Eff) hEff).K ∧
        (familyTwist degx (effMonomialCone (BW := J) Eff) hEff).good t
    · rw [TwistSeries.coeff_mul _ _ hK] at h
      obtain ⟨q, hq, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨hq1, hq2, hqt⟩ :=
        ((familyTwist degx (effMonomialCone (BW := J) Eff) hEff).mem_anti t q).mp hq
      have hj1 : q.1 = (0, Finsupp.single j 1) := by
        by_contra hne
        have h0 : (familySeries degx (effMonomialCone (BW := J) Eff) hEff
            (ptFam (0, Finsupp.single j 1))).coeff q.1 = 0 := by
          rw [familySeries_coeff]
          by_cases hKq : q.1 ∈ (familyTwist degx (effMonomialCone (BW := J) Eff) hEff).K ∧
              (familyTwist degx (effMonomialCone (BW := J) Eff) hEff).good q.1
          · rw [if_pos hKq]
            exact ptFam_of_ne hne
          · rw [if_neg hKq]
        rw [h0] at hqne
        simp at hqne
      have h2 : ((ℓ.map (fun j => familySeries degx (effMonomialCone (BW := J) Eff) hEff
          (ptFam (0, Finsupp.single j 1)))).prod).coeff q.2 ≠ 0 := by
        intro h0
        rw [h0] at hqne
        simp at hqne
      obtain ⟨ih1, ih2⟩ := ih h2
      have hsnd : t.2 = Finsupp.single j 1 + q.2.2 := by
        have hh := congrArg Prod.snd hqt
        rw [hj1] at hh
        exact hh.symm
      refine ⟨?_, ?_⟩
      · have hfst : t.1 = q.1.1 + q.2.1 := by
          rw [← hqt]; rfl
        rw [hj1, show ((0, Finsupp.single j 1) : Lam × (J →₀ ℕ)).1 = (0 : Lam) from rfl, ih1,
          zero_add] at hfst
        exact hfst
      · rw [hsnd, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl, ih2, List.length_cons]
        omega
    · exfalso
      have h0 : ((familySeries degx (effMonomialCone (BW := J) Eff) hEff
          (ptFam (0, Finsupp.single j 1))) *
          (ℓ.map (fun j => familySeries degx (effMonomialCone (BW := J) Eff) hEff
            (ptFam (0, Finsupp.single j 1)))).prod).coeff t = 0 := by
        rw [show ((familySeries degx (effMonomialCone (BW := J) Eff) hEff
            (ptFam (0, Finsupp.single j 1))) *
            (ℓ.map (fun j => familySeries degx (effMonomialCone (BW := J) Eff) hEff
              (ptFam (0, Finsupp.single j 1)))).prod).coeff t =
            (if t ∈ (familyTwist degx (effMonomialCone (BW := J) Eff) hEff).K ∧
              (familyTwist degx (effMonomialCone (BW := J) Eff) hEff).good t
            then _ else 0) from rfl, if_neg hK]
      exact absurd h0 h

/-- Linearity of `f` applied to a `Finsupp.sum`, pushed through the support sum. -/
private theorem map_sum_finsupp {α : Type*} {M N : Type*} [Zero M] [AddCommMonoid M]
    [AddCommMonoid N] [Module ℂ M] [Module ℂ N] (f : M →ₗ[ℂ] N) (s : α →₀ M)
    (g : α → M → M) :
    f (s.sum g) = s.sum fun a b => f (g a b) := by
  show f (∑ a ∈ s.support, g a (s a)) = Finsupp.sum s fun a b => f (g a b)
  rw [map_sum]
  rfl

/-- If all coefficients of `w` at the left member of an anti-pair of `s` vanish, then the
same holds for `u * w` for any `u`. -/
private theorem coeff_mul_left_zero {G : Type*} [AddCommMonoid G] {T : TwistData G}
    (u w : AddMonoidAlgebra (TwistSeries T) ℤ) (s : G) (a : ℤ)
    (hw : ∀ a₂ : ℤ, ∀ q' ∈ T.anti s, (w.coeff a₂).coeff q'.1 = 0) :
    ∀ q ∈ T.anti s, ((u * w).coeff a).coeff q.1 = 0 := by
  intro q hq
  by_cases hK : q.1 ∈ T.K ∧ T.good q.1
  · rw [AddMonoidAlgebra.coeff_mul,
      show ((u.coeff.sum fun a₁ r₁ => w.coeff.sum fun a₂ r₂ =>
          if a₁ + a₂ = a then r₁ * r₂ else 0)).coeff q.1 =
        TwistSeries.coeffHom T q.1 _ by rw [TwistSeries.coeffHom_apply],
      map_sum_finsupp (TwistSeries.coeffHom T q.1) u.coeff
        (fun a₁ r₁ => w.coeff.sum fun a₂ r₂ => if a₁ + a₂ = a then r₁ * r₂ else 0)]
    refine Finset.sum_eq_zero fun a₁ _ => ?_
    change TwistSeries.coeffHom T q.1
      (w.coeff.sum fun a₂ r₂ => if a₁ + a₂ = a then u.coeff a₁ * r₂ else 0) = 0
    rw [map_sum_finsupp (TwistSeries.coeffHom T q.1) w.coeff
      (fun a₂ r₂ => if a₁ + a₂ = a then u.coeff a₁ * r₂ else 0)]
    refine Finset.sum_eq_zero fun a₂ _ => ?_
    show (TwistSeries.coeffHom T q.1)
      (if a₁ + a₂ = a then u.coeff a₁ * w.coeff a₂ else 0) = 0
    by_cases h2 : a₁ + a₂ = a
    · rw [if_pos h2, TwistSeries.coeffHom_apply, TwistSeries.coeff_mul _ _ hK]
      refine Finset.sum_eq_zero fun p₂ hp₂ => ?_
      obtain ⟨hp21, hp22, hsum⟩ := (T.mem_anti q.1 p₂).mp hp₂
      obtain ⟨hqK1, hq2, hqs⟩ := (T.mem_anti s q).mp hq
      have hp₂' : (p₂.2, p₂.1 + q.2) ∈ T.anti s := by
        rw [T.mem_anti]
        refine ⟨hp22, T.K.add_mem hp21 hq2, ?_⟩
        calc p₂.2 + (p₂.1 + q.2) = (p₂.2 + p₂.1) + q.2 := (add_assoc _ _ _).symm
          _ = (p₂.1 + p₂.2) + q.2 := by rw [add_comm p₂.2 p₂.1]
          _ = q.1 + q.2 := by rw [hsum]
          _ = s := hqs
      have hz' : (w.coeff a₂).coeff p₂.2 = 0 := hw a₂ (p₂.2, p₂.1 + q.2) hp₂'
      rw [hz', mul_zero]
    · rw [if_neg h2]
      exact map_zero _
  · exact TwistSeries.coeff_eq_zero _ q.1 hK

/-- If all coefficients of `w` at the left member of an anti-pair of `s` vanish, then the
same holds for `w * u` for any `u`. -/
private theorem coeff_mul_right_zero {G : Type*} [AddCommMonoid G] {T : TwistData G}
    (u w : AddMonoidAlgebra (TwistSeries T) ℤ) (s : G) (a : ℤ)
    (hw : ∀ a₁ : ℤ, ∀ q' ∈ T.anti s, (w.coeff a₁).coeff q'.1 = 0) :
    ∀ q ∈ T.anti s, ((w * u).coeff a).coeff q.1 = 0 := by
  intro q hq
  by_cases hK : q.1 ∈ T.K ∧ T.good q.1
  · rw [AddMonoidAlgebra.coeff_mul,
      show ((w.coeff.sum fun a₁ r₁ => u.coeff.sum fun a₂ r₂ =>
          if a₁ + a₂ = a then r₁ * r₂ else 0)).coeff q.1 =
        TwistSeries.coeffHom T q.1 _ by rw [TwistSeries.coeffHom_apply],
      map_sum_finsupp (TwistSeries.coeffHom T q.1) w.coeff
        (fun a₁ r₁ => u.coeff.sum fun a₂ r₂ => if a₁ + a₂ = a then r₁ * r₂ else 0)]
    refine Finset.sum_eq_zero fun a₁ _ => ?_
    change TwistSeries.coeffHom T q.1
      (u.coeff.sum fun a₂ r₂ => if a₁ + a₂ = a then w.coeff a₁ * r₂ else 0) = 0
    rw [map_sum_finsupp (TwistSeries.coeffHom T q.1) u.coeff
      (fun a₂ r₂ => if a₁ + a₂ = a then w.coeff a₁ * r₂ else 0)]
    refine Finset.sum_eq_zero fun a₂ _ => ?_
    show (TwistSeries.coeffHom T q.1)
      (if a₁ + a₂ = a then w.coeff a₁ * u.coeff a₂ else 0) = 0
    by_cases h2 : a₁ + a₂ = a
    · rw [if_pos h2, TwistSeries.coeffHom_apply, TwistSeries.coeff_mul _ _ hK]
      refine Finset.sum_eq_zero fun p₂ hp₂ => ?_
      obtain ⟨hp21, hp22, hsum⟩ := (T.mem_anti q.1 p₂).mp hp₂
      obtain ⟨hqK1, hq2, hqs⟩ := (T.mem_anti s q).mp hq
      have hp₂' : (p₂.1, p₂.2 + q.2) ∈ T.anti s := by
        rw [T.mem_anti]
        refine ⟨hp21, T.K.add_mem hp22 hq2, ?_⟩
        calc p₂.1 + (p₂.2 + q.2) = (p₂.1 + p₂.2) + q.2 := (add_assoc _ _ _).symm
          _ = q.1 + q.2 := by rw [hsum]
          _ = s := hqs
      have hz' : (w.coeff a₁).coeff p₂.1 = 0 := hw a₁ (p₂.1, p₂.2 + q.2) hp₂'
      rw [hz', mul_zero, zero_mul]
    · rw [if_neg h2]
      exact map_zero _
  · exact TwistSeries.coeff_eq_zero _ q.1 hK

private noncomputable abbrev StageTarget := LaurentPolynomial (TwistSeries (familyTwist degx (effMonomialCone (BW := J) Eff) hEff))

/-- A finite double sum of an antisymmetric `G` is zero in a `ℂ`-algebra. -/
private theorem double_sum_eq_zero_of_antimut {ι : Type*} {R : Type*} [Ring R] [Algebra ℂ R]
    (s : Finset ι) (G : ι → ι → R) (hG : ∀ i j, G i j = - G j i) :
    ∑ i ∈ s, ∑ j ∈ s, G i j = 0 := by
  have hS : ∑ i ∈ s, ∑ j ∈ s, G i j = - ∑ i ∈ s, ∑ j ∈ s, G i j := by
    calc ∑ i ∈ s, ∑ j ∈ s, G i j
        = ∑ j ∈ s, ∑ i ∈ s, G i j := Finset.sum_comm
      _ = ∑ j ∈ s, ∑ i ∈ s, - G j i := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hG i j
      _ = ∑ j ∈ s, - ∑ i ∈ s, G j i := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_neg_distrib _
      _ = - ∑ j ∈ s, ∑ i ∈ s, G j i := by
          rw [Finset.sum_neg_distrib]
      _ = - ∑ i ∈ s, ∑ j ∈ s, G i j := rfl
  have h2 : (2 : ℂ) • ∑ i ∈ s, ∑ j ∈ s, G i j = 0 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    exact add_eq_zero_iff_eq_neg.mpr hS
  exact (IsUnit.smul_eq_zero (isUnit_iff_ne_zero.mpr two_ne_zero)).mp h2

/-- Sending `Q^d` to the monomial of its lattice class and each bulk variable to itself is a
homomorphism to Laurent polynomials in `λ` over the signed series in the lattice class and the
bulk variables. Each coefficient of the image vanishes on a deep enough step of the filtration by
energy, word length and position of the variables. -/
theorem exists_stageEvaluation (hcoord : ∀ d, coord d ∈ Eff)
    (hfib : ∀ l, {d | coord d = l}.Finite) :
    ∃ Θ : EulerPoly Γ degx →ₐ[ℂ]
        LaurentPolynomial (TwistSeries (familyTwist degx (effMonomialCone Eff) hEff)),
      (∀ (a : ℤ) (d : Γ), Θ (eulerPolyMonomial Γ degx a d) =
        LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          fun s => if s = (coord d, 0) then 1 else 0) * LaurentPolynomial.T a) ∧
      (∀ j : J, Θ (eulerPolyVar Γ degx j) =
        LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          fun s => if s = (0, Finsupp.single j 1) then 1 else 0)) ∧
      ∀ s : Lam × (J →₀ ℕ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x ∈ novikovFiltration ω degx pos n,
        ∀ a : ℤ, ((Θ x).coeff a).coeff s = 0 := by
  classical
  -- The value `C (fam (ptFam (coord d, 0))) * T a` is central.
  have hmemZ : ∀ (d : Γ) (a : ℤ),
      LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
        (ptFam (coord d, (0 : J →₀ ℕ)))) * LaurentPolynomial.T a ∈
      Subalgebra.center ℂ
        (LaurentPolynomial (TwistSeries (familyTwist degx (effMonomialCone Eff) hEff))) :=
    fun d a => Subalgebra.mem_center_iff.mpr (fun b => by
    have hC : b * LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
        (ptFam (coord d, (0 : J →₀ ℕ)))) =
        LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
        (ptFam (coord d, (0 : J →₀ ℕ)))) * b :=
      (comm_C_zero degx Eff hEff (coord d) (hcoord d) b).symm
    have hT : b * LaurentPolynomial.T a = LaurentPolynomial.T a * b :=
      (LaurentPolynomial.commute_T a b).symm
    calc b * (LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
            (ptFam (coord d, (0 : J →₀ ℕ)))) * LaurentPolynomial.T a)
        = (b * LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
            (ptFam (coord d, (0 : J →₀ ℕ))))) * LaurentPolynomial.T a := (mul_assoc _ _ _).symm
      _ = (LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
            (ptFam (coord d, (0 : J →₀ ℕ)))) * b) * LaurentPolynomial.T a := by rw [hC]
      _ = LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
            (ptFam (coord d, (0 : J →₀ ℕ)))) * (b * LaurentPolynomial.T a) := mul_assoc _ _ _
      _ = LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
            (ptFam (coord d, (0 : J →₀ ℕ)))) * (LaurentPolynomial.T a * b) := by rw [hT]
      _ = (LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
            (ptFam (coord d, (0 : J →₀ ℕ)))) * LaurentPolynomial.T a) * b := (mul_assoc _ _ _).symm)
  -- The A₀-generator substitution as a monoid hom into the center.
  let hF2 : Multiplicative (ℤ × Γ) →* Subalgebra.center ℂ
      (LaurentPolynomial (TwistSeries (familyTwist degx (effMonomialCone Eff) hEff))) := {
    toFun := fun x => ⟨LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
        (ptFam (coord x.toAdd.2, (0 : J →₀ ℕ)))) * LaurentPolynomial.T x.toAdd.1,
      hmemZ x.toAdd.2 x.toAdd.1⟩
    map_one' := by
      refine Subtype.ext ?_
      show LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          (ptFam (coord (0 : Γ), (0 : J →₀ ℕ)))) * LaurentPolynomial.T (0 : ℤ) = 1
      rw [show coord (0 : Γ) = (0 : Lam) from map_zero coord]
      rw [fam_ptFam_zero degx Eff hEff, map_one, LaurentPolynomial.T_zero, mul_one]
    map_mul' := by
      intro x y
      refine Subtype.ext ?_
      show (LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          (ptFam (coord (x.toAdd + y.toAdd).2, (0 : J →₀ ℕ)))) *
          LaurentPolynomial.T (x.toAdd + y.toAdd).1) =
        (LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          (ptFam (coord x.toAdd.2, (0 : J →₀ ℕ)))) * LaurentPolynomial.T x.toAdd.1) *
        (LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          (ptFam (coord y.toAdd.2, (0 : J →₀ ℕ)))) * LaurentPolynomial.T y.toAdd.1)
      show (LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          (ptFam (coord (x.toAdd.2 + y.toAdd.2), (0 : J →₀ ℕ)))) *
          LaurentPolynomial.T (x.toAdd.1 + y.toAdd.1)) = _
      rw [map_add coord]
      have hfadd := fam_ptFam_add degx Eff hEff (coord x.toAdd.2) (coord y.toAdd.2)
        (hcoord x.toAdd.2) (hcoord y.toAdd.2)
      rw [hfadd, map_mul, LaurentPolynomial.T_add x.toAdd.1 y.toAdd.1]
      have hC2 : LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          (ptFam (coord y.toAdd.2, (0 : J →₀ ℕ)))) * LaurentPolynomial.T x.toAdd.1 =
          LaurentPolynomial.T x.toAdd.1 * LaurentPolynomial.C
            (familySeries degx (effMonomialCone Eff) hEff
            (ptFam (coord y.toAdd.2, (0 : J →₀ ℕ)))) :=
        (comm_C_zero degx Eff hEff (coord y.toAdd.2) (hcoord y.toAdd.2)
          (LaurentPolynomial.T x.toAdd.1)).eq
      rw [mul_assoc (LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          (ptFam (coord x.toAdd.2, (0 : J →₀ ℕ)))))
          (LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          (ptFam (coord y.toAdd.2, (0 : J →₀ ℕ)))))
          (LaurentPolynomial.T x.toAdd.1 * LaurentPolynomial.T y.toAdd.1),
        ← mul_assoc (LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          (ptFam (coord y.toAdd.2, (0 : J →₀ ℕ))))) _ (LaurentPolynomial.T y.toAdd.1),
        hC2,
        mul_assoc (LaurentPolynomial.T x.toAdd.1)
          (LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          (ptFam (coord y.toAdd.2, (0 : J →₀ ℕ)))))
          (LaurentPolynomial.T y.toAdd.1),
        ← mul_assoc (LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          (ptFam (coord x.toAdd.2, (0 : J →₀ ℕ))))) (LaurentPolynomial.T x.toAdd.1) _]
  }
  -- The A₀-part map into the target.
  let fA : AddMonoidAlgebra ℂ (ℤ × Γ) →ₐ[ℂ] Subalgebra.center ℂ (StageTarget degx Eff hEff) :=
    AddMonoidAlgebra.lift ℂ (Subalgebra.center ℂ (StageTarget degx Eff hEff)) (ℤ × Γ) hF2
  -- The even part into the center.
  let hgEven : MvPolynomial {j : J // Even (degx j)} ℂ →ₐ[ℂ] Subalgebra.center ℂ (StageTarget degx Eff hEff) :=
    MvPolynomial.aeval (fun e => ⟨LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
      (ptFam (0, Finsupp.single e.1 1))),
      Subalgebra.mem_center_iff.mpr fun b => (comm_C_even degx Eff hEff e.1 e.2 b).symm.eq⟩)
  let hgEvenT := (Subalgebra.center ℂ (StageTarget degx Eff hEff)).val.comp hgEven
  -- Anticommutation of the odd-variable series at the family level.
  have htwift_anti : ∀ (e e' : {j : J // Odd (degx j)}),
      familySeries degx (effMonomialCone Eff) hEff (ptFam (0, Finsupp.single e.1 1)) *
      familySeries degx (effMonomialCone Eff) hEff (ptFam (0, Finsupp.single e'.1 1)) =
      - (familySeries degx (effMonomialCone Eff) hEff (ptFam (0, Finsupp.single e'.1 1)) *
        familySeries degx (effMonomialCone Eff) hEff (ptFam (0, Finsupp.single e.1 1))) := by
    intro e e'
    have hf : ∀ p, (familySeries degx (effMonomialCone Eff) hEff
        (ptFam (0, Finsupp.single e.1 1))).coeff p ≠ 0 →
        (Odd (degx e.1) ↔ Odd (p.2.sum fun j n => (n : ℤ) * degx j)) := by
      intro p hp
      rw [familySeries_coeff] at hp
      by_cases h : p ∈ (familyTwist degx (effMonomialCone Eff) hEff).K ∧
          (familyTwist degx (effMonomialCone Eff) hEff).good p
      · rw [ite_eq_left h] at hp
        have hpp : p = (0, Finsupp.single e.1 1) := by
          by_contra hne
          exact hp (ptFam_of_ne hne)
        subst hpp
        simp
      · rw [ite_eq_right h] at hp
        exact (hp rfl).elim
    have hg : ∀ p, (familySeries degx (effMonomialCone Eff) hEff
        (ptFam (0, Finsupp.single e'.1 1))).coeff p ≠ 0 →
        (Odd (degx e'.1) ↔ Odd (p.2.sum fun j n => (n : ℤ) * degx j)) := by
      intro p hp
      rw [familySeries_coeff] at hp
      by_cases h : p ∈ (familyTwist degx (effMonomialCone Eff) hEff).K ∧
          (familyTwist degx (effMonomialCone Eff) hEff).good p
      · rw [ite_eq_left h] at hp
        have hpp : p = (0, Finsupp.single e'.1 1) := by
          by_contra hne
          exact hp (ptFam_of_ne hne)
        subst hpp
        simp
      · rw [ite_eq_right h] at hp
        exact (hp rfl).elim
    have h := familyTwist_mul_eq_superSwapSign degx (effMonomialCone (BW := J) Eff) hEff
      degx e.1 e'.1 _ _ hf hg
    rw [superSwapSign_def, if_pos ⟨e.2, e'.2⟩, neg_one_smul] at h
    exact h
  -- Anticommutation at the level of the `C`-images.
  have hCanti : ∀ (e e' : {j : J // Odd (degx j)}),
      LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff (ptFam (0, Finsupp.single e.1 1))) *
      LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff (ptFam (0, Finsupp.single e'.1 1))) =
      - (LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff (ptFam (0, Finsupp.single e'.1 1))) *
        LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff (ptFam (0, Finsupp.single e.1 1)))) := by
    intro e e'
    rw [← map_mul, ← map_mul, ← map_neg, htwift_anti e e']
  -- The odd part: send the odd variable `e` to the anticommuting `C w_e`.
  let hf₀ : ({j : J // Odd (degx j)} →₀ ℂ) →ₗ[ℂ] StageTarget degx Eff hEff :=
    Finsupp.lsum ℂ fun e => LinearMap.toSpanSingleton ℂ (StageTarget degx Eff hEff)
      (LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
        (ptFam (0, Finsupp.single e.1 1))))
  have hcond : ∀ v : {j : J // Odd (degx j)} →₀ ℂ, hf₀ v * hf₀ v = 0 := by
    intro v
    show (Finsupp.lsum ℂ fun e => LinearMap.toSpanSingleton ℂ (StageTarget degx Eff hEff)
        (LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          (ptFam (0, Finsupp.single e.1 1))))) v *
      (Finsupp.lsum ℂ fun e => LinearMap.toSpanSingleton ℂ (StageTarget degx Eff hEff)
        (LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          (ptFam (0, Finsupp.single e.1 1))))) v = 0
    have hF : ∀ i j : {j : J // Odd (degx j)},
        (v i • LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          (ptFam (0, Finsupp.single i.1 1)))) *
        (v j • LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          (ptFam (0, Finsupp.single j.1 1)))) =
        - ((v j • LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          (ptFam (0, Finsupp.single j.1 1)))) *
        (v i • LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          (ptFam (0, Finsupp.single i.1 1))))) := by
      intro i j
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (v i) (v j), hCanti i j, smul_neg]
    rw [Finsupp.lsum_apply,
      show (v.sum fun e => ⇑(LinearMap.toSpanSingleton ℂ (StageTarget degx Eff hEff)
              (LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
                (ptFam (0, Finsupp.single e.1 1)))))) =
          ∑ e ∈ v.support, v e • LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
              (ptFam (0, Finsupp.single e.1 1))) from rfl,
      Finset.sum_mul_sum]
    exact double_sum_eq_zero_of_antimut _ _ hF
  -- The odd part as an algebra hom.
  let hgOdd : ExteriorAlgebra ℂ ({j : J // Odd (degx j)} →₀ ℂ) →ₐ[ℂ] StageTarget degx Eff hEff :=
    ExteriorAlgebra.lift ℂ ⟨hf₀, hcond⟩
  -- The bulk tensor product of the even and odd parts.
  have hInner : ∀ (x : MvPolynomial {j : J // Even (degx j)} ℂ)
      (y : ExteriorAlgebra ℂ ({j : J // Odd (degx j)} →₀ ℂ)),
      Commute (hgEvenT x) (hgOdd y) := fun x y =>
    (Subalgebra.mem_center_iff.mp (hgEven x).2 (hgOdd y)).symm
  let ΘBulk : BulkSuperPolynomialAlgebra ℂ degx →ₐ[ℂ] StageTarget degx Eff hEff :=
    Algebra.TensorProduct.lift hgEvenT hgOdd hInner
  -- Commutation across the two factors of `EulerPoly`.
  have hThetaInner : ∀ (x : AddMonoidAlgebra ℂ (ℤ × Γ))
      (y : BulkSuperPolynomialAlgebra ℂ degx),
      Commute (((Subalgebra.center ℂ (StageTarget degx Eff hEff)).val.comp fA) x) (ΘBulk y) :=
    fun x y => (Subalgebra.mem_center_iff.mp (fA x).2 (ΘBulk y)).symm
  -- The type `EulerPoly Γ degx` is the tensor product, but that unfolding is not visible
  -- from this module; `hdef` is the public equation.
  have hdef : (AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx) =
      EulerPoly Γ degx := (EulerPoly_def Γ degx).symm
  -- The monomials of `EulerPoly`, transported to the tensor product.
  have hcast_mon : ∀ a : ℤ, ∀ d : Γ,
      eulerPolyMonomial Γ degx a d =
        cast hdef
          (AddMonoidAlgebra.single (a, d) (1 : ℂ) ⊗ₜ[ℂ]
            (1 : BulkSuperPolynomialAlgebra ℂ degx)) :=
    fun a d => (eq_cast_iff_heq).mpr (eulerPolyMonomial_def Γ degx a d)
  have hcast_var : ∀ j : J,
      eulerPolyVar Γ degx j =
        cast hdef
          ((1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ] bulkGenerator ℂ degx j) :=
    fun j => (eq_cast_iff_heq).mpr (eulerPolyVar_def Γ degx j)
  -- The tensor map, viewed as a hom of `EulerPoly`: the two types are definitionally
  -- equal in the companion module `stage_evaluation/api.lean`.
  let lift : AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx →ₐ[ℂ]
      StageTarget degx Eff hEff :=
    Algebra.TensorProduct.lift ((Subalgebra.center ℂ (StageTarget degx Eff hEff)).val.comp fA)
      ΘBulk hThetaInner
  -- The stage-evaluation homomorphism, transported onto `EulerPoly`.
  let Θ : EulerPoly Γ degx →ₐ[ℂ] StageTarget degx Eff hEff :=
    (eulerPolyHomOfTensorAlgHom lift).1
  have hΘ : ∀ x : AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx,
      Θ (cast hdef x) = lift x := (eulerPolyHomOfTensorAlgHom lift).2
  have hmonomial : ∀ a : ℤ, ∀ d : Γ,
      Θ (eulerPolyMonomial Γ degx a d) =
        LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          fun s => if s = (coord d, 0) then 1 else 0) * LaurentPolynomial.T a := by
    intro a d
    rw [hcast_mon a d, hΘ,
      Algebra.TensorProduct.lift_tmul, map_one ΘBulk, mul_one]
    show ((fA (AddMonoidAlgebra.single (a, d) (1 : ℂ))).val) = _
    rw [show fA = AddMonoidAlgebra.lift ℂ (Subalgebra.center ℂ (StageTarget degx Eff hEff))
        (ℤ × Γ) hF2 from rfl, AddMonoidAlgebra.lift_single, Subalgebra.coe_smul, one_smul]
    rfl
  have hvar : ∀ j : J,
      Θ (eulerPolyVar Γ degx j) =
        LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          fun s => if s = (0, Finsupp.single j 1) then 1 else 0) := by
    intro j
    rw [hcast_var j, hΘ, Algebra.TensorProduct.lift_tmul,
      map_one ((Subalgebra.center ℂ (StageTarget degx Eff hEff)).val.comp fA), one_mul]
    show ΘBulk (bulkGenerator ℂ degx j) = _
    rw [show bulkGenerator ℂ degx j = if h : Even (degx j) then
          MvPolynomial.X ⟨j, h⟩ ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ ({j : J // Odd (degx j)} →₀ ℂ))
        else (1 : MvPolynomial {j : J // Even (degx j)} ℂ) ⊗ₜ[ℂ]
          ExteriorAlgebra.ι ℂ (Finsupp.single ⟨j, Int.not_even_iff_odd.mp h⟩ (1 : ℂ)) from rfl]
    by_cases h : Even (degx j)
    · rw [dif_pos h, show ΘBulk = Algebra.TensorProduct.lift hgEvenT hgOdd hInner from rfl,
        Algebra.TensorProduct.lift_tmul, map_one hgOdd, mul_one]
      have hx : hgEven (MvPolynomial.X ⟨j, h⟩) =
          ⟨LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
            (ptFam (0, Finsupp.single j 1))),
            Subalgebra.mem_center_iff.mpr fun b =>
              (comm_C_even degx Eff hEff j h b).symm.eq⟩ :=
        MvPolynomial.aeval_X _ _
      show ((hgEven (MvPolynomial.X ⟨j, h⟩)).val) = _
      rw [hx]
      rfl
    · rw [dif_neg h, show ΘBulk = Algebra.TensorProduct.lift hgEvenT hgOdd hInner from rfl,
        Algebra.TensorProduct.lift_tmul, map_one hgEvenT, one_mul]
      show hgOdd (ExteriorAlgebra.ι ℂ
          (Finsupp.single ⟨j, Int.not_even_iff_odd.mp h⟩ (1 : ℂ))) = _
      rw [show hgOdd = ExteriorAlgebra.lift ℂ ⟨hf₀, hcond⟩ from rfl,
        ExteriorAlgebra.lift_ι_apply, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply, one_smul]
      rfl
  -- The product of the monomials of the odd and even variables.
  have hprod : ∀ ℓ : List J,
      Θ ((ℓ.map (eulerPolyVar Γ degx)).prod) =
        (ℓ.map (fun j => LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
          (ptFam (0, Finsupp.single j 1))))).prod := by
    intro ℓ
    induction ℓ with
    | nil => rw [List.map_nil, List.prod_nil, map_one, List.map_nil, List.prod_nil]
    | cons j ℓ ih =>
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, map_mul, ih]
        congr 1
        exact hvar j
  have hCprod : ∀ ℓ : List J,
      (ℓ.map (fun j => LaurentPolynomial.C (familySeries degx (effMonomialCone Eff) hEff
        (ptFam (0, Finsupp.single j 1))))).prod =
      LaurentPolynomial.C ((ℓ.map (fun j => familySeries degx (effMonomialCone Eff) hEff
        (ptFam (0, Finsupp.single j 1)))).prod) := by
    intro ℓ
    induction ℓ with
    | nil => rw [List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, map_one]
    | cons j ℓ ih =>
        rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, map_mul, ih]
  have hgen : ∀ ℓ : List J,
      Θ ((ℓ.map (eulerPolyVar Γ degx)).prod) =
        LaurentPolynomial.C ((ℓ.map (fun j => familySeries degx (effMonomialCone Eff) hEff
          (ptFam (0, Finsupp.single j 1)))).prod) := fun ℓ => (hprod ℓ).trans (hCprod ℓ)
  refine ⟨Θ, hmonomial, hvar, ?_⟩
  intro s
  -- The support sets in the second variable.
  set antiS := (familyTwist degx (effMonomialCone (BW := J) Eff) hEff).anti s with hantiS
  set Tset : Finset Lam := antiS.image (fun p => p.1.1) with hTset
  set U : Finset Γ := Tset.biUnion fun l => (hfib l).toFinset with hU
  set n₀₀ := U.sup (fun d => ⌈max 0 (ω d)⌉₊) with hn₀₁
  set n₀' := s.2.sum (fun j n => n) with hn₀₂
  set n₀'' := s.2.support.sup (fun j => pos j + 1) with hn₀₃
  refine ⟨max n₀₀ (max n₀' n₀''), fun n hn x hx a => ?_⟩
  have hn0 : n₀₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn0' : n₀' ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn0'' : n₀'' ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hp : ∀ y ∈ novikovFiltration ω degx pos n,
      ∀ a : ℤ, ∀ q ∈ antiS, ((Θ y).coeff a).coeff q.1 = 0 := by
    intro y hy
    have hy' : y ∈ TwoSidedIdeal.span (laurentFiltrationGenerators ω degx pos (n + 1)) := by
      rw [novikovFiltration_def, TwoSidedIdeal.mem_asIdeal] at hy
      exact hy
    refine TwoSidedIdeal.span_induction ?_ ?_ ?_ ?_ ?_ ?_ hy'
    · -- Generators.
      rintro g hg
      have hg' : g ∈ novikovFiltrationGenerators ω degx pos (n + 1) := hg
      rw [novikovFiltrationGenerators_def] at hg'
      rcases hg' with ⟨d, hd, rfl⟩ | ⟨ℓ, hℓ, hpos, rfl⟩ | ⟨j, hj, rfl⟩
      · -- `Q^d` with `n + 1 ≤ ω d`.
        have h1 : Θ (eulerPolyMonomial Γ degx 0 d) = LaurentPolynomial.C
            (familySeries degx (effMonomialCone Eff) hEff
              (ptFam (coord d, (0 : J →₀ ℕ)))) := by
          have h2 := hmonomial 0 d
          rw [LaurentPolynomial.T_zero, mul_one] at h2
          exact h2
        intro a q hq
        obtain ⟨hqK1, hqK2, hqs⟩ := (familyTwist degx (effMonomialCone (BW := J) Eff)
          hEff).mem_anti s q |>.mp hq
        rw [h1, LaurentPolynomial.C_apply]
        by_cases ha : a = 0
        · rw [if_pos ha, familySeries_coeff]
          by_cases hKq : q.1 ∈ (familyTwist degx (effMonomialCone (BW := J) Eff) hEff).K ∧
              (familyTwist degx (effMonomialCone (BW := J) Eff) hEff).good q.1
          · rw [if_pos hKq]
            by_cases hqe : q.1 = (coord d, (0 : J →₀ ℕ))
            · exfalso
              have hdU : d ∈ U := by
                rw [hU, Finset.mem_biUnion]
                refine ⟨q.1.1, ?_, ?_⟩
                · rw [hTset, Finset.mem_image]
                  exact ⟨q, hq, rfl⟩
                · rw [Set.Finite.mem_toFinset]
                  exact (congrArg Prod.fst hqe).symm
              have hgd : ⌈max 0 (ω d)⌉₊ ≤ n := by
                have hb := Finset.le_sup (f := fun d => ⌈max 0 (ω d)⌉₊) hdU
                exact Nat.le_trans hb hn0
              have hle_real : ω d ≤ (n : ℝ) := by
                have h2 : ω d ≤ (⌈max 0 (ω d)⌉₊ : ℝ) :=
                  le_trans (le_max_right _ _) (Nat.le_ceil _)
                have h3 : (⌈max 0 (ω d)⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hgd
                linarith
              rw [Nat.cast_add, Nat.cast_one] at hd
              linarith
            · exact ptFam_of_ne hqe
          · rw [if_neg hKq]
        · rw [if_neg ha]
          rfl
      · -- Monomials of length `n + 1` in variables with small position.
        intro a q hq
        obtain ⟨hqK1, hqK2, hqs⟩ := (familyTwist degx (effMonomialCone (BW := J) Eff)
          hEff).mem_anti s q |>.mp hq
        rw [hgen ℓ, LaurentPolynomial.C_apply]
        by_cases ha : a = 0
        · rw [if_pos ha]
          by_contra hW
          have hz := fam_single_prod_coeff_ne_zero degx Eff hEff ℓ hW
          obtain ⟨_, hz2⟩ := hz
          have hs2 : q.1.2 ≤ s.2 := by
            rw [← congrArg Prod.snd hqs]
            exact Finsupp.le_def.mpr fun j => Nat.le_add_right _ _
          have hsum_le : q.1.2.sum (fun j n => n) ≤ s.2.sum (fun j n => n) :=
            finsupp_sum_le hs2
          rw [hz2] at hsum_le
          rw [hn₀₂] at hn0'
          omega
        · rw [if_neg ha]
          rfl
      · -- The variable `x_j` with large position.
        intro a q hq
        obtain ⟨hqK1, hqK2, hqs⟩ := (familyTwist degx (effMonomialCone (BW := J) Eff)
          hEff).mem_anti s q |>.mp hq
        have h1 : Θ (eulerPolyVar Γ degx j) = LaurentPolynomial.C
            (familySeries degx (effMonomialCone Eff) hEff
              (ptFam (0, Finsupp.single j 1))) := hvar j
        rw [h1, LaurentPolynomial.C_apply]
        by_cases ha : a = 0
        · rw [if_pos ha, familySeries_coeff]
          by_cases hKq : q.1 ∈ (familyTwist degx (effMonomialCone (BW := J) Eff) hEff).K ∧
              (familyTwist degx (effMonomialCone (BW := J) Eff) hEff).good q.1
          · rw [if_pos hKq]
            by_cases hqe : q.1 = (0, Finsupp.single j 1)
            · exfalso
              have hmem : j ∈ s.2.support := by
                have hh := congrArg Prod.snd hqs
                rw [hqe, Prod.snd_add] at hh
                change Finsupp.single j 1 + q.2.2 = s.2 at hh
                rw [Finsupp.mem_support_iff, ← hh, Finsupp.add_apply, Finsupp.single_eq_same,
                  add_comm]
                exact Nat.succ_ne_zero _
              have hle := Finset.le_sup (f := fun j => pos j + 1) hmem
              rw [hn₀₃] at hn0''
              omega
            · exact ptFam_of_ne hqe
          · rw [if_neg hKq]
        · rw [if_neg ha]
          rfl
    · -- Zero.
      intro a q hq
      rw [map_zero]
      rfl
    · -- Addition.
      rintro x y hx hy hxI hyI
      intro a q hq
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, TwistSeries.coeff_add,
        hxI a q hq, hyI a q hq, add_zero]
    · -- Negation.
      rintro x hx hxI
      intro a q hq
      rw [map_neg, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, TwistSeries.coeff_neg,
        hxI a q hq, neg_zero]
    · -- Left absorption.
      rintro r x hx hxI
      intro a q hq
      rw [map_mul]
      exact coeff_mul_left_zero (Θ r) (Θ x) s a hxI q hq
    · -- Right absorption.
      rintro r x hx hxI
      intro a q hq
      rw [map_mul]
      exact coeff_mul_right_zero (Θ r) (Θ x) s a hxI q hq
  by_cases hs : s ∈ (familyTwist degx (effMonomialCone (BW := J) Eff) hEff).K
  · exact hp x hx a (s, 0) (by
      rw [hantiS, (familyTwist degx (effMonomialCone (BW := J) Eff) hEff).mem_anti]
      exact ⟨hs, (familyTwist degx (effMonomialCone (BW := J) Eff) hEff).K.zero_mem,
        add_zero s⟩)
  · exact TwistSeries.coeff_eq_zero _ s (fun h => hs h.1)

end HodgeAtoms
