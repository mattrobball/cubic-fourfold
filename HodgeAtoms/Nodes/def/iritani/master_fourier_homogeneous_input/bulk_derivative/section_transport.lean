module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.genuszero
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.monomial
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.tangent_transport
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api

public section

namespace HodgeAtoms

/-- The epsilon sign of a reindexing intertwines the left bulk Fourier coefficient in `J`
with the left bulk Fourier coefficient in `I`. -/
theorem monomialEpsilonSign_mul_fourierLeftBulkCoefficient
    {J I : Type*} [LinearOrder J] [LinearOrder I]
    (e : J ≃ I) (oddI : I → Bool)
    (wJ : J → ℤ) (wI : I → ℤ)
    (hwJ : ∀ j, Odd (wJ j) ↔ oddI (e j) = true)
    (hwI : ∀ a, Odd (wI a) ↔ oddI a = true)
    (a : J) (m : J →₀ ℕ) :
    monomialEpsilonSign e oddI (m + Finsupp.single a 1) * fourierLeftBulkCoefficient wJ a m =
      monomialEpsilonSign e oddI m * fourierLeftBulkCoefficient wI (e a) (m.mapDomain e) := by
  classical
  have hmap_add : (m + Finsupp.single a 1).mapDomain e = m.mapDomain e + Finsupp.single (e a) 1 := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  have hrep_iff :
      (∃ i : J, Odd (wJ i) ∧ 1 < m i + Finsupp.single a 1 i) ↔
        (∃ b : I, Odd (wI b) ∧ 1 < (m.mapDomain e) b + Finsupp.single (e a) 1 b) := by
    constructor
    · rintro ⟨i, hi, hlt⟩
      refine ⟨e i, (hwI (e i)).mpr ((hwJ i).mp hi), ?_⟩
      rw [Finsupp.mapDomain_apply_of_injective e.injective, Finsupp.single_apply] at *
      by_cases h : a = i
      · subst h; simpa using hlt
      · have hne : e a ≠ e i := fun heq => h (e.injective heq)
        simpa [h, hne] using hlt
    · rintro ⟨b, hb, hlt⟩
      obtain ⟨i, rfl⟩ := e.surjective b
      refine ⟨i, (hwJ i).mpr ((hwI (e i)).mp hb), ?_⟩
      rw [Finsupp.mapDomain_apply_of_injective e.injective] at hlt
      by_cases h : a = i
      · subst h; simpa using hlt
      · have hne : e a ≠ e i := fun heq => h (e.injective heq)
        simpa [h, hne] using hlt
  by_cases hrep : ∃ i : J, Odd (wJ i) ∧ 1 < m i + Finsupp.single a 1 i
  · rw [fourierLeftBulkCoefficient_eq_zero_of_repeated_odd wJ a m hrep,
      fourierLeftBulkCoefficient_eq_zero_of_repeated_odd wI (e a) (m.mapDomain e) (hrep_iff.mp hrep),
      mul_zero, mul_zero]
  · have hrepI : ¬ ∃ b : I, Odd (wI b) ∧ 1 < (m.mapDomain e) b + Finsupp.single (e a) 1 b :=
      fun h => hrep (hrep_iff.mpr h)
    have hsq : ∀ j, oddI (e j) = true → (Finsupp.single a (1 : ℕ) + m) j ≤ 1 := by
      intro j hj
      by_contra hlt
      push Not at hlt
      apply hrep
      refine ⟨j, (hwJ j).mpr hj, ?_⟩
      rw [add_comm] at hlt
      simpa [Finsupp.add_apply] using hlt
    have hkos := monomialEpsilonSign_mul_bulkKoszulSign_append e oddI (Finsupp.single a 1) m hsq
    rw [add_comm (Finsupp.single a 1) m, Finsupp.mapDomain_single] at hkos
    have heps_single : monomialEpsilonSign e oddI (Finsupp.single a 1) = 1 := by
      rw [monomialEpsilonSign_eq]
      have hsort : (Finsupp.single a 1).toMultiset.sort (· ≤ ·) = [a] := by
        rw [Finsupp.toMultiset_single]
        simp
      rw [hsort]
      have hmod := monomialInversionCount_map_modEq e oddI [a]
      rw [List.map_cons, List.map_nil,
        monomialInversionCount_eq_tails, monomialInversionCount_eq_tails] at hmod
      simp only [List.tails, List.map_cons, List.map_nil,
        List.countP_nil, ite_self, List.sum_cons, List.sum_nil, add_zero, zero_add] at hmod
      exact (negOnePow_eq_of_modEq hmod).symm.trans (pow_zero (-1 : ℤ))
    rw [heps_single, one_mul] at hkos
    let bJ : J → ℤ := fun j => if oddI (e j) then 1 else 0
    let bI : I → ℤ := fun x => if oddI x then 1 else 0
    have hcrossJ : bulkCrossExp bJ (Finsupp.single a 1) m =
        if Odd (wJ a) then m.sum (fun i n => if i < a ∧ Odd (wJ i) then n else 0) else 0 := by
      rw [bulkCrossExp_def, Finsupp.sum_single_index (by simp)]
      simp only [one_mul]
      by_cases ha : Odd (wJ a)
      · have hab : Odd (bJ a) := by
          have h1 := (hwJ a).mp ha
          simp [bJ, h1]
        rw [ite_eq_left ha]
        apply Finsupp.sum_congr
        intro i _
        have hi : Odd (bJ i) ↔ Odd (wJ i) := by
          rw [hwJ i]
          by_cases h : oddI (e i) = true <;> simp [bJ, h]
        by_cases hia : i < a ∧ Odd (wJ i)
        · rw [ite_eq_left ⟨hab, hi.mpr hia.2, hia.1⟩, ite_eq_left hia]
        · rw [ite_eq_right (fun h => hia ⟨h.2.2, hi.mp h.2.1⟩), ite_eq_right hia]
      · have hab : ¬ Odd (bJ a) := by
          have h1 : oddI (e a) ≠ true := fun h => ha ((hwJ a).mpr h)
          simp [bJ, h1]
        rw [ite_eq_right ha]
        apply Finset.sum_eq_zero
        intro i _
        dsimp only
        rw [ite_eq_right (fun h => hab h.1)]
    have hcrossI : bulkCrossExp bI (Finsupp.single (e a) 1) (m.mapDomain e) =
        if Odd (wI (e a)) then
          (m.mapDomain e).sum (fun i n => if i < e a ∧ Odd (wI i) then n else 0)
        else 0 := by
      rw [bulkCrossExp_def, Finsupp.sum_single_index (by simp)]
      simp only [one_mul]
      by_cases ha : Odd (wI (e a))
      · have hab : Odd (bI (e a)) := by
          have h1 := (hwI (e a)).mp ha
          simp [bI, h1]
        rw [ite_eq_left ha]
        apply Finsupp.sum_congr
        intro i _
        have hi : Odd (bI i) ↔ Odd (wI i) := by
          rw [hwI i]
          by_cases h : oddI i = true <;> simp [bI, h]
        by_cases hia : i < e a ∧ Odd (wI i)
        · rw [ite_eq_left ⟨hab, hi.mpr hia.2, hia.1⟩, ite_eq_left hia]
        · rw [ite_eq_right (fun h => hia ⟨h.2.2, hi.mp h.2.1⟩), ite_eq_right hia]
      · have hab : ¬ Odd (bI (e a)) := by
          have h1 : oddI (e a) ≠ true := fun h => ha ((hwI (e a)).mpr h)
          simp [bI, h1]
        rw [ite_eq_right ha]
        apply Finset.sum_eq_zero
        intro i _
        dsimp only
        rw [ite_eq_right (fun h => hab h.1)]
    rw [bulkKoszulSign_sort_append (fun j => if oddI (e j) then (1 : ℤ) else 0)
        (Finsupp.single a 1) m,
      bulkKoszulSign_sort_append (fun x => if oddI x then (1 : ℤ) else 0)
        (Finsupp.single (e a) 1) (m.mapDomain e)] at hkos
    rw [show bulkCrossExp (fun j => if oddI (e j) then (1 : ℤ) else 0) (Finsupp.single a 1) m =
        bulkCrossExp bJ (Finsupp.single a 1) m from rfl,
      show bulkCrossExp (fun x => if oddI x then (1 : ℤ) else 0) (Finsupp.single (e a) 1)
          (m.mapDomain e) =
        bulkCrossExp bI (Finsupp.single (e a) 1) (m.mapDomain e) from rfl,
      hcrossJ, hcrossI] at hkos
    rw [fourierLeftBulkCoefficient_of_not_repeated wJ a m hrep,
      fourierLeftBulkCoefficient_of_not_repeated wI (e a) (m.mapDomain e) hrepI,
      Finsupp.mapDomain_apply_of_injective e.injective, ← mul_assoc, ← mul_assoc, hkos]

/-- Transport of the constant-section bulk quantum differential equation along reindexings
`e : J ≃ I` of the bulk coordinates and `eb : K ≃ L` of the cohomology basis. -/
theorem constantSections_bulk_qde_transport
    {H D J I K L : Type} [AddCommGroup H] [Module (Polynomial ℂ) H]
    [AddCommMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J] [LinearOrder I]
    (e : J ≃ I) (eb : K ≃ L)
    (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
    (bulkJ : J → H) (bulkI : I → H) (hbulk : ∀ j, bulkI (e j) = bulkJ j)
    (thetaJ : J → ℤ) (thetaI : I → ℤ) (htheta : ∀ j, thetaI (e j) = thetaJ j)
    (oddJ : J → Bool) (oddI : I → Bool) (hoddJ : ∀ j, oddJ j = decide (Odd (thetaJ j)))
    (hoddI : ∀ j, oddI j = decide (Odd (thetaI j)))
    (correlator : D → ℕ → List H → Module.Dual (Polynomial ℂ) H)
    (basisJ : K → H) (basisI : L → H) (hbasis : ∀ k, basisI (eb k) = basisJ k)
    (degJ : K → ℕ) (degI : L → ℕ) (hdeg : ∀ k, degI (eb k) = degJ k)
    (curve : D → ℤ) (a : J)
    (qI : L → D → (I →₀ ℕ) → ((L × ℕ) →₀ Polynomial ℂ))
    (hloop : ∀ i d m u, qI i d m u ≠ 0 → u.2 = 0)
    (hweight : ∀ i, FourierPositiveInputWeight curve thetaI degI (degI i + 2 - thetaI (e a)) (qI i))
    (hqde : ∀ (i : L) (d : D) (m : I →₀ ℕ) (j : ℕ),
      (((fourierLeftBulkCoefficient
          (fun c => if Odd (thetaI c) then (1 : ℤ) else 0) (e a) m : ℤ) : Polynomial ℂ) •
        genusZeroFundamentalSolution pairing bulkI oddI correlator (basisI i)
          (decide (Odd (degI i))) d (m + Finsupp.single (e a) 1) (j + 1)) =
      fundamentalSolutionTangentCoefficient pairing bulkI oddI correlator basisI
        (fun i => decide (Odd (degI i))) (qI i) d m (-(j : ℤ))) :
    ∃ qJ : K → D → (J →₀ ℕ) → ((K × ℕ) →₀ Polynomial ℂ),
      (∀ i d m u, qJ i d m u ≠ 0 → u.2 = 0) ∧
      (∀ i, FourierPositiveInputWeight curve thetaJ degJ (degJ i + 2 - thetaJ a) (qJ i)) ∧
      ∀ (i : K) (d : D) (m : J →₀ ℕ) (j : ℕ),
        (((fourierLeftBulkCoefficient
            (fun c => if Odd (thetaJ c) then (1 : ℤ) else 0) a m : ℤ) : Polynomial ℂ) •
          genusZeroFundamentalSolution pairing bulkJ oddJ correlator (basisJ i)
            (decide (Odd (degJ i))) d (m + Finsupp.single a 1) (j + 1)) =
        fundamentalSolutionTangentCoefficient pairing bulkJ oddJ correlator basisJ
          (fun i => decide (Odd (degJ i))) (qJ i) d m (-(j : ℤ)) := by
  classical
  have hweight' : ∀ i,
      (∀ d m, (∃ j, Odd (thetaI j) ∧ 1 < m j) → qI i d m = 0) ∧
        ∀ d m b0 z k, ((qI i d m (b0, z)).coeff k) ≠ 0 →
          curve d + m.sum (fun j e => (e : ℤ) * thetaI j) +
            degI b0 + 2 * (z : ℤ) + 2 * (k : ℤ) = degI i + 2 - thetaI (e a) :=
    fun i => (fourierPositiveInputWeight_iff curve thetaI degI (degI i + 2 - thetaI (e a))
      (qI i)).mp (hweight i)
  have hodd : ∀ j, oddI (e j) = oddJ j := by
    intro j
    rw [hoddI, htheta, hoddJ]
  have heps : ∀ m : J →₀ ℕ,
      monomialEpsilonSign e oddI m * monomialEpsilonSign e oddI m = 1 := by
    intro m
    rw [monomialEpsilonSign_eq, ← pow_add]
    exact Even.neg_one_pow ⟨_, rfl⟩
  have hmove : ∀ q : (L × ℕ) →₀ Polynomial ℂ,
      Finsupp.equivMapDomain (eb.prodCongr (Equiv.refl ℕ))
        (Finsupp.equivMapDomain (eb.symm.prodCongr (Equiv.refl ℕ)) q) = q := by
    intro q
    rw [← Finsupp.equivMapDomain_trans]
    have hcomp : (eb.symm.prodCongr (Equiv.refl ℕ)).trans
        (eb.prodCongr (Equiv.refl ℕ)) = Equiv.refl (L × ℕ) := by
      ext ⟨l, z⟩ <;>
        simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_def,
          Equiv.apply_symm_apply]
    rw [hcomp, Finsupp.equivMapDomain_refl]
  have hcapply : ∀ (i : K) (d : D) (m : J →₀ ℕ) (k : K) (z : ℕ),
      Finsupp.equivMapDomain (eb.symm.prodCongr (Equiv.refl ℕ))
        (qI (eb i) d (m.mapDomain e)) (k, z) =
        qI (eb i) d (m.mapDomain e) (eb k, z) := by
    intro i d m k z
    rw [Finsupp.equivMapDomain_apply]
    rfl
  set qJw : K → D → (J →₀ ℕ) → ((K × ℕ) →₀ Polynomial ℂ) := fun i d m =>
    ((monomialEpsilonSign e oddI m : ℤ) : Polynomial ℂ) •
      Finsupp.equivMapDomain (eb.symm.prodCongr (Equiv.refl ℕ))
        (qI (eb i) d (m.mapDomain e)) with hqJw
  refine ⟨qJw, ?_, ?_, ?_⟩
  · intro i d m u hne
    obtain ⟨k, z⟩ := u
    rw [hqJw] at hne
    simp only [Finsupp.smul_apply, smul_eq_mul, hcapply] at hne
    have hqI : qI (eb i) d (m.mapDomain e) (eb k, z) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hne
      exact hne rfl
    exact hloop (eb i) d (m.mapDomain e) (eb k, z) hqI
  · intro i
    rw [fourierPositiveInputWeight_iff]
    refine And.intro ?_ ?_
    · intro d m hbad
      obtain ⟨j, hoddj, hgt⟩ := hbad
      have h0 : qI (eb i) d (m.mapDomain e) = 0 :=
        (hweight' (eb i)).1 d (m.mapDomain e)
          ⟨e j, by rw [htheta]; exact hoddj, by
            rw [Finsupp.mapDomain_apply_of_injective e.injective]; exact hgt⟩
      rw [hqJw]
      ext ⟨k, z⟩
      simp [h0]
    · intro d m b0 z k h
      have hq : qJw i d m (b0, z) =
          ((monomialEpsilonSign e oddI m : ℤ) : Polynomial ℂ) *
            qI (eb i) d (m.mapDomain e) (eb b0, z) := by
        rw [hqJw]
        simp only []
        simp [Finsupp.smul_apply, smul_eq_mul, hcapply]
      rw [hq, Polynomial.coeff_intCast_mul] at h
      have h2 : (qI (eb i) d (m.mapDomain e) (eb b0, z)).coeff k ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h
        exact h rfl
      have h3 := (hweight' (eb i)).2 d (m.mapDomain e) (eb b0) z k h2
      have hsum : (m.mapDomain e).sum (fun a' e' => (e' : ℤ) * thetaI a') =
          m.sum (fun j e' => (e' : ℤ) * thetaJ j) := by
        rw [Finsupp.sum_mapDomain_index (fun b => by simp) (fun b m₁ m₂ => by
          push_cast; ring)]
        exact Finset.sum_congr rfl fun j _ => by simp only []; rw [htheta]
      rw [hsum, hdeg, hdeg, htheta] at h3
      exact h3
  · intro i d m j
    by_cases hm : ∀ k, oddJ k = true → m k ≤ 1
    · by_cases hma : ∀ k, oddJ k = true → (m + Finsupp.single a (1 : ℕ)) k ≤ 1
      · have hma' : ∀ k, oddI (e k) = true → (m + Finsupp.single a (1 : ℕ)) k ≤ 1 :=
          fun k hk => hma k (by rw [← hodd k]; exact hk)
        have h1 := hqde (eb i) d (m.mapDomain e) j
        have hbasisI : basisI (eb i) = basisJ i := hbasis i
        have hdegI : decide (Odd (degI (eb i))) = decide (Odd (degJ i)) :=
          congrArg (fun x => decide (Odd x)) (hdeg i)
        rw [hbasisI, hdegI] at h1
        have hmap_add : m.mapDomain e + Finsupp.single (e a) 1 =
            (m + Finsupp.single a 1).mapDomain e := by
          rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
        rw [hmap_add] at h1
        have hS := genusZeroFundamentalSolution_transport e pairing bulkJ bulkI oddJ oddI
          correlator hbulk hodd (basisJ i) (decide (Odd (degJ i))) d (m + Finsupp.single a 1)
          (j + 1) hma'
        rw [hS] at h1
        rw [← Int.cast_smul_eq_zsmul (Polynomial ℂ)
          (monomialEpsilonSign e oddI (m + Finsupp.single a 1))] at h1
        rw [smul_smul] at h1
        have hwJ : ∀ c, Odd (if Odd (thetaJ c) then (1 : ℤ) else 0) ↔ oddI (e c) = true := by
          intro c
          rw [hodd c, hoddJ c]
          by_cases hc : Odd (thetaJ c) <;> simp [hc]
        have hwI : ∀ c, Odd (if Odd (thetaI c) then (1 : ℤ) else 0) ↔ oddI c = true := by
          intro c
          rw [hoddI c]
          by_cases hc : Odd (thetaI c) <;> simp [hc]
        have hfl := monomialEpsilonSign_mul_fourierLeftBulkCoefficient e oddI
          (fun c => if Odd (thetaJ c) then (1 : ℤ) else 0)
          (fun c => if Odd (thetaI c) then (1 : ℤ) else 0) hwJ hwI a m
        have hcoeff_eq :
            ((fourierLeftBulkCoefficient
                (fun c => if Odd (thetaI c) then (1 : ℤ) else 0) (e a) (m.mapDomain e) : ℤ) :
                Polynomial ℂ) *
              ((monomialEpsilonSign e oddI (m + Finsupp.single a 1) : ℤ) : Polynomial ℂ) =
            ((monomialEpsilonSign e oddI m : ℤ) : Polynomial ℂ) *
              ((fourierLeftBulkCoefficient
                (fun c => if Odd (thetaJ c) then (1 : ℤ) else 0) a m : ℤ) : Polynomial ℂ) := by
          have hmul : fourierLeftBulkCoefficient
                (fun c => if Odd (thetaI c) then (1 : ℤ) else 0) (e a) (m.mapDomain e) *
              monomialEpsilonSign e oddI (m + Finsupp.single a 1) =
              monomialEpsilonSign e oddI m *
                fourierLeftBulkCoefficient
                  (fun c => if Odd (thetaJ c) then (1 : ℤ) else 0) a m := by
            have h1' := congrArg (fun x => monomialEpsilonSign e oddI (m + Finsupp.single a 1) * x) hfl
            have h2' := congrArg (fun x => monomialEpsilonSign e oddI m * x) h1'
            calc fourierLeftBulkCoefficient
                    (fun c => if Odd (thetaI c) then (1 : ℤ) else 0) (e a) (m.mapDomain e) *
                  monomialEpsilonSign e oddI (m + Finsupp.single a 1)
                = monomialEpsilonSign e oddI m * monomialEpsilonSign e oddI m *
                    (fourierLeftBulkCoefficient
                      (fun c => if Odd (thetaI c) then (1 : ℤ) else 0) (e a) (m.mapDomain e) *
                    monomialEpsilonSign e oddI (m + Finsupp.single a 1)) := by
                  rw [heps m, one_mul]
              _ = monomialEpsilonSign e oddI m *
                    (monomialEpsilonSign e oddI (m + Finsupp.single a 1) *
                      (monomialEpsilonSign e oddI m *
                        fourierLeftBulkCoefficient
                          (fun c => if Odd (thetaI c) then (1 : ℤ) else 0) (e a) (m.mapDomain e))) := by
                  ring
              _ = monomialEpsilonSign e oddI m *
                    (monomialEpsilonSign e oddI (m + Finsupp.single a 1) *
                      (monomialEpsilonSign e oddI (m + Finsupp.single a 1) *
                        fourierLeftBulkCoefficient
                          (fun c => if Odd (thetaJ c) then (1 : ℤ) else 0) a m)) := by
                  rw [← hfl]
              _ = monomialEpsilonSign e oddI m *
                    ((monomialEpsilonSign e oddI (m + Finsupp.single a 1) *
                      monomialEpsilonSign e oddI (m + Finsupp.single a 1)) *
                      fourierLeftBulkCoefficient
                        (fun c => if Odd (thetaJ c) then (1 : ℤ) else 0) a m) := by
                  ring
              _ = monomialEpsilonSign e oddI m *
                    fourierLeftBulkCoefficient
                      (fun c => if Odd (thetaJ c) then (1 : ℤ) else 0) a m := by
                  rw [heps (m + Finsupp.single a 1), one_mul]
          rw [← Int.cast_mul, ← Int.cast_mul, hmul]
        rw [hcoeff_eq, ← smul_smul] at h1
        have hbasisOdd : ∀ k, (fun l => decide (Odd (degI l))) (eb k) =
            (fun k => decide (Odd (degJ k))) k :=
          fun k => congrArg (fun x => decide (Odd x)) (hdeg k)
        have hcc : ∀ (u : J →₀ ℕ),
            (((monomialEpsilonSign e oddI u : ℤ) : Polynomial ℂ) *
              ((monomialEpsilonSign e oddI u : ℤ) : Polynomial ℂ)) = 1 := by
          intro u
          rw [← Int.cast_mul, heps u, Int.cast_one]
        have hM := fundamentalSolutionTangentCoefficient_transport
          (A := Polynomial ℂ) e eb pairing bulkJ bulkI hbulk oddJ oddI hodd correlator
          basisJ basisI (fun k => decide (Odd (degJ k))) (fun l => decide (Odd (degI l)))
          hbasis hbasisOdd
          (fun d' u => ((monomialEpsilonSign e oddI u : ℤ) : Polynomial ℂ) • qJw i d' u)
          (qI (eb i))
          (by
            intro d' u
            have hpJ : ((monomialEpsilonSign e oddI u : ℤ) : Polynomial ℂ) • qJw i d' u =
                Finsupp.equivMapDomain (eb.symm.prodCongr (Equiv.refl ℕ))
                  (qI (eb i) d' (u.mapDomain e)) := by
              rw [hqJw]
              simp only []
              ext x
              simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.equivMapDomain_apply]
              rw [← mul_assoc, hcc u, one_mul]
            show qI (eb i) d' (u.mapDomain e) =
              Finsupp.equivMapDomain (eb.prodCongr (Equiv.refl ℕ))
                (((monomialEpsilonSign e oddI u : ℤ) : Polynomial ℂ) • qJw i d' u)
            rw [hpJ, hmove])
          d m (-(j : ℤ)) hm
        have hfun : (fun d' u => ((monomialEpsilonSign e oddI u : ℤ) : Polynomial ℂ) •
            ((fun d'' u' => ((monomialEpsilonSign e oddI u' : ℤ) : Polynomial ℂ) •
              qJw i d'' u') d' u)) = qJw i := by
          funext d' u
          simp only []
          rw [smul_smul, hcc u, one_smul]
        rw [hfun] at hM
        rw [hM] at h1
        have hcancel := congrArg
          (fun x => ((monomialEpsilonSign e oddI m : ℤ) : Polynomial ℂ) • x) h1
        rw [← mul_smul, hcc m, one_smul, ← mul_smul, hcc m, one_smul] at hcancel
        exact hcancel
      · -- `m` is odd-squarefree, `m + e_a` repeats an odd coordinate (so `a` is odd and `m a ≥ 1`)
        push Not at hma
        obtain ⟨k, hk, hgt⟩ := hma
        have hrepJ : ∃ c : J, Odd (if Odd (thetaJ c) then (1 : ℤ) else 0) ∧
            1 < m c + Finsupp.single a 1 c := by
          refine ⟨k, ?_, by simpa [Finsupp.add_apply] using hgt⟩
          rw [hoddJ k] at hk
          have hok : Odd (thetaJ k) := of_decide_eq_true hk
          simp [hok]
        have hrepI : ∃ c : I, Odd (if Odd (thetaI c) then (1 : ℤ) else 0) ∧
            1 < (m.mapDomain e) c + Finsupp.single (e a) 1 c := by
          refine ⟨e k, ?_, ?_⟩
          · rw [hoddJ k] at hk
            have hok : Odd (thetaJ k) := of_decide_eq_true hk
            rw [← htheta k] at hok
            simp [hok]
          · rw [Finsupp.mapDomain_apply_of_injective e.injective]
            by_cases hka : a = k
            · subst hka; simpa using hgt
            · have hne : e a ≠ e k := fun heq => hka (e.injective heq)
              simpa [hka, hne] using hgt
        have hL0 : fourierLeftBulkCoefficient
            (fun c => if Odd (thetaJ c) then (1 : ℤ) else 0) a m = 0 :=
          fourierLeftBulkCoefficient_eq_zero_of_repeated_odd _ a m hrepJ
        have hLI0 : fourierLeftBulkCoefficient
            (fun c => if Odd (thetaI c) then (1 : ℤ) else 0) (e a) (m.mapDomain e) = 0 :=
          fourierLeftBulkCoefficient_eq_zero_of_repeated_odd _ (e a) (m.mapDomain e) hrepI
        have h1 := hqde (eb i) d (m.mapDomain e) j
        rw [hLI0, Int.cast_zero, zero_smul] at h1
        have hbasisOdd : ∀ k, (fun l => decide (Odd (degI l))) (eb k) =
            (fun k => decide (Odd (degJ k))) k :=
          fun k => congrArg (fun x => decide (Odd x)) (hdeg k)
        have hcc : ∀ (u : J →₀ ℕ),
            (((monomialEpsilonSign e oddI u : ℤ) : Polynomial ℂ) *
              ((monomialEpsilonSign e oddI u : ℤ) : Polynomial ℂ)) = 1 := by
          intro u
          rw [← Int.cast_mul, heps u, Int.cast_one]
        have hM := fundamentalSolutionTangentCoefficient_transport
          (A := Polynomial ℂ) e eb pairing bulkJ bulkI hbulk oddJ oddI hodd correlator
          basisJ basisI (fun k => decide (Odd (degJ k))) (fun l => decide (Odd (degI l)))
          hbasis hbasisOdd
          (fun d' u => ((monomialEpsilonSign e oddI u : ℤ) : Polynomial ℂ) • qJw i d' u)
          (qI (eb i))
          (by
            intro d' u
            have hpJ : ((monomialEpsilonSign e oddI u : ℤ) : Polynomial ℂ) • qJw i d' u =
                Finsupp.equivMapDomain (eb.symm.prodCongr (Equiv.refl ℕ))
                  (qI (eb i) d' (u.mapDomain e)) := by
              rw [hqJw]
              simp only []
              ext x
              simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.equivMapDomain_apply]
              rw [← mul_assoc, hcc u, one_mul]
            show qI (eb i) d' (u.mapDomain e) =
              Finsupp.equivMapDomain (eb.prodCongr (Equiv.refl ℕ))
                (((monomialEpsilonSign e oddI u : ℤ) : Polynomial ℂ) • qJw i d' u)
            rw [hpJ, hmove])
          d m (-(j : ℤ)) hm
        have hfun : (fun d' u => ((monomialEpsilonSign e oddI u : ℤ) : Polynomial ℂ) •
            ((fun d'' u' => ((monomialEpsilonSign e oddI u' : ℤ) : Polynomial ℂ) •
              qJw i d'' u') d' u)) = qJw i := by
          funext d' u
          simp only []
          rw [smul_smul, hcc u, one_smul]
        rw [hfun] at hM
        rw [hM] at h1
        have hcancel := congrArg
          (fun x => ((monomialEpsilonSign e oddI m : ℤ) : Polynomial ℂ) • x) h1
        rw [smul_zero, smul_smul, hcc m, one_smul] at hcancel
        rw [hL0, Int.cast_zero, zero_smul, hcancel]
    · -- `m` itself repeats an odd coordinate: both sides are zero
      push Not at hm
      obtain ⟨k, hk, hgt⟩ := hm
      have hrepJ : ∃ c : J, Odd (if Odd (thetaJ c) then (1 : ℤ) else 0) ∧
          1 < m c + Finsupp.single a 1 c := by
        refine ⟨k, ?_, by omega⟩
        rw [hoddJ k] at hk
        have hok : Odd (thetaJ k) := of_decide_eq_true hk
        simp [hok]
      have hL0 : fourierLeftBulkCoefficient
          (fun c => if Odd (thetaJ c) then (1 : ℤ) else 0) a m = 0 :=
        fourierLeftBulkCoefficient_eq_zero_of_repeated_odd _ a m hrepJ
      have hR0 : fundamentalSolutionTangentCoefficient pairing bulkJ oddJ correlator basisJ
          (fun i => decide (Odd (degJ i))) (qJw i) d m (-(j : ℤ)) = 0 :=
        fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree pairing bulkJ oddJ
          correlator basisJ _ (qJw i) d m (-(j : ℤ)) (fun h => Nat.not_lt.mpr (h k hk) hgt)
      rw [hL0, Int.cast_zero, zero_smul, hR0]

end HodgeAtoms
