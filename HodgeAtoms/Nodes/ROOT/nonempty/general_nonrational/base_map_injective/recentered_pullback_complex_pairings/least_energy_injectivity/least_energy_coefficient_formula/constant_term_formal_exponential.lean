module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.constant_term_ring_hom.exponent_zero_ring_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.least_energy_injectivity.least_energy_coefficient_formula.constant_term_formal_exponential.energy_factor_length_bound
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Algebra.Algebra.Rat

public section

open MvPowerSeries
open HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.least_energy_injectivity.least_energy_coefficient_formula.constant_term_formal_exponential"]
theorem constant_term_formal_exponential
    {M K I : Type*} [AddCommMonoid M] [Field K] [CharZero K] [Fintype I]
    (energy : M →+ ℝ)
    (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
    (finite_energy_sublevels : ∀ E : ℝ, {β : M | energy β ≤ E}.Finite) :
    let B := TauCeti.NovikovSeries K M energy
    let S := MvPowerSeries I B
    let T := MvPowerSeries I K
    let q : B →+* K :=
      Classical.choose (HodgeAtoms.ESeries.exponentZeroRingHom energy positive)
    (∀ a : B, q a = a.coeff 0) ∧
      ∃ expS : S → S, ∃ expT : T → T,
        (∀ h : S,
          (MvPowerSeries.coeff (0 : I →₀ ℕ) h).coeff 0 = 0 →
          ∀ (β : M) (J : I →₀ ℕ),
            ∃ N : ℕ,
              (∀ r : ℕ, N ≤ r →
                ((MvPowerSeries.coeff J (h ^ r)).coeff β) = 0) ∧
              ((MvPowerSeries.coeff J (expS h)).coeff β) =
                ∑ r ∈ Finset.range N,
                  ((MvPowerSeries.coeff J (h ^ r)).coeff β) *
                    ((Nat.factorial r : K)⁻¹)) ∧
        (∀ g : T,
          MvPowerSeries.coeff (0 : I →₀ ℕ) g = 0 →
          ∀ J : I →₀ ℕ,
            ∃ N : ℕ,
              (∀ r : ℕ, N ≤ r → MvPowerSeries.coeff J (g ^ r) = 0) ∧
              MvPowerSeries.coeff J (expT g) =
                ∑ r ∈ Finset.range N,
                  MvPowerSeries.coeff J (g ^ r) * ((Nat.factorial r : K)⁻¹)) ∧
        (∀ h : S,
          (MvPowerSeries.coeff (0 : I →₀ ℕ) h).coeff 0 = 0 →
          MvPowerSeries.constantCoeff (MvPowerSeries.map q h) = 0 ∧
          MvPowerSeries.map q (expS h) = expT (MvPowerSeries.map q h)) := by
  classical
  let B := TauCeti.NovikovSeries K M energy
  let S := MvPowerSeries I B
  let T := MvPowerSeries I K
  let q : B →+* K := Classical.choose (HodgeAtoms.ESeries.exponentZeroRingHom energy positive)
  let N : M → ℕ := fun δ => Classical.choose
    (energy_factor_length_bound energy (fun a b => energy.map_add a b)
      energy.map_zero positive finite_energy_sublevels δ)
  let energyFilteredFormalExponential :
      (h : {h : MvPowerSeries I B //
        (MvPowerSeries.constantCoeff h).coeff 0 = 0}) → MvPowerSeries I B :=
    fun h => fun d =>
      { coeff := fun δ => ∑ r ∈ Finset.range (N δ + d.degree + 1),
          PowerSeries.coeff r (PowerSeries.exp K) *
            (MvPowerSeries.coeff d (h.val ^ r)).coeff δ
        finite_lt := fun C => (finite_energy_sublevels C).subset (fun _ hδ => hδ.2.le) }
  let expS : S → S := fun h =>
    if hh : (MvPowerSeries.constantCoeff h).coeff 0 = 0 then
      energyFilteredFormalExponential ⟨h, hh⟩
    else 0
  let expT : T → T := fun g =>
    if hg : MvPowerSeries.coeff (0 : I →₀ ℕ) g = 0 then
      PowerSeries.subst g (PowerSeries.exp K)
    else 0
  have old :
        let q₀ := Classical.choose (ESeries.exponentZeroRingHom (K := K) energy positive)
        let π := MvPowerSeries.map (σ := I) q₀
        (∀ h : {h : MvPowerSeries I (TauCeti.NovikovSeries K M energy) //
            (MvPowerSeries.constantCoeff h).coeff 0 = 0},
          ∀ (δ : M) (d : I →₀ ℕ), ∃ N : ℕ,
            (∀ r : ℕ, N < r → (MvPowerSeries.coeff d (h.val ^ r)).coeff δ = 0) ∧
            (MvPowerSeries.coeff d
              (energyFilteredFormalExponential h)).coeff δ =
                ∑ r ∈ Finset.range (N + 1),
                  PowerSeries.coeff r (PowerSeries.exp K) *
                    (MvPowerSeries.coeff d (h.val ^ r)).coeff δ) ∧
        (∀ g : MvPowerSeries I K, MvPowerSeries.constantCoeff g = 0 →
          ∀ d : I →₀ ℕ,
            (∀ r : ℕ, d.degree < r → MvPowerSeries.coeff d (g ^ r) = 0) ∧
            MvPowerSeries.coeff d (PowerSeries.subst g (PowerSeries.exp K)) =
              ∑ r ∈ Finset.range (d.degree + 1),
                PowerSeries.coeff r (PowerSeries.exp K) * MvPowerSeries.coeff d (g ^ r)) ∧
        (∀ h : {h : MvPowerSeries I (TauCeti.NovikovSeries K M energy) //
            (MvPowerSeries.constantCoeff h).coeff 0 = 0},
          MvPowerSeries.constantCoeff (π h.val) = 0 ∧
          π (energyFilteredFormalExponential h) =
            PowerSeries.subst (π h.val) (PowerSeries.exp K)) := by
      classical
      have joint_vanish
          (h : {h : MvPowerSeries I (TauCeti.NovikovSeries K M energy) //
            (MvPowerSeries.constantCoeff h).coeff 0 = 0}) (δ : M) (d : I →₀ ℕ)
          (r : ℕ) (hr : N δ + d.degree < r) :
          (MvPowerSeries.coeff d (h.val ^ r)).coeff δ = 0 := by
        let B := TauCeti.NovikovSeries K M energy
        have mul_witness (a b : B) (δ : M) (hab : (a * b).coeff δ ≠ 0) :
            ∃ α β : M, α + β = δ ∧ a.coeff α ≠ 0 ∧ b.coeff β ≠ 0 := by
          exact TauCeti.NovikovSeries.exists_add_eq_of_coeff_mul_ne_zero hab
        have sum_coeff (s : Finset (ℕ →₀ (I →₀ ℕ))) (a : (ℕ →₀ (I →₀ ℕ)) → B) (δ : M) :
            (∑ i ∈ s, a i).coeff δ = ∑ i ∈ s, (a i).coeff δ :=
          TauCeti.NovikovSeries.coeff_sum s a δ
        have prod_witness (s : Finset ℕ) (a : ℕ → B) (δ : M)
            (ha : (∏ i ∈ s, a i).coeff δ ≠ 0) :
            ∃ f : ℕ → M, (∑ i ∈ s, f i) = δ ∧ ∀ i ∈ s, (a i).coeff (f i) ≠ 0 := by
          induction s using Finset.induction_on generalizing δ with
          | empty =>
            have hδ : δ = 0 := by
              rw [Finset.prod_empty, TauCeti.NovikovSeries.coeff_one] at ha
              by_contra hn
              simp [hn] at ha
            exact ⟨fun _ => 0, by simp [hδ], by simp⟩
          | @insert i s hi ih =>
            rw [Finset.prod_insert hi] at ha
            obtain ⟨α, β, hsum, hα, hβ⟩ := mul_witness _ _ _ ha
            obtain ⟨f, hf, hfnz⟩ := ih β hβ
            refine ⟨Function.update f i α, ?_, ?_⟩
            · rw [Finset.sum_insert hi, Function.update_self]
              convert hsum using 1
              rw [← hf]
              apply congrArg (α + ·)
              apply Finset.sum_congr rfl
              intro j hj
              exact Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
            · intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hj
              · simpa using hα
              · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
                exact hfnz j hj
        by_contra hnonzero
        rw [MvPowerSeries.coeff_pow, sum_coeff] at hnonzero
        obtain ⟨l, hl, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnonzero
        obtain ⟨f, hf, hfnz⟩ := prod_witness _ _ _ hprod
        have hl' : ∑ i ∈ Finset.range r, l i = d := (Finset.mem_finsuppAntidiag.mp hl).1
        let s := (Finset.range r).filter fun i => f i ≠ 0
        have hs_sum : ∑ i ∈ s, f i = δ := by
          rw [← hf]
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro i hi his
          by_contra hne
          exact his (Finset.mem_filter.mpr ⟨hi, hne⟩)
        let e := s.equivFin
        have hs_bound : s.card ≤ N δ := by
          apply Classical.choose_spec
            (energy_factor_length_bound energy (fun a b => energy.map_add a b)
              energy.map_zero positive finite_energy_sublevels δ) s.card
            (fun i => f (e.symm i).val)
          · intro i
            exact (Finset.mem_filter.mp (e.symm i).property).2
          · calc
              ∑ i : Fin s.card, f (e.symm i).val = ∑ i : s, f i.val :=
                Equiv.sum_comp e.symm (fun i : s => f i.val)
              _ = ∑ i ∈ s, f i := Finset.sum_coe_sort s f
              _ = δ := hs_sum
        have hdegree : ∑ i ∈ Finset.range r, (l i).degree = d.degree := by
          rw [← hl', map_sum]
        have hcount : r ≤ s.card + d.degree := by
          calc
            r = ∑ _i ∈ Finset.range r, (1 : ℕ) := by simp
            _ ≤ ∑ i ∈ Finset.range r, ((if f i ≠ 0 then 1 else 0) + (l i).degree) := by
              apply Finset.sum_le_sum
              intro i hi
              by_cases hfi : f i ≠ 0
              · simp [hfi]
              · have hfi' : f i = 0 := not_ne_iff.mp hfi
                have hli : l i ≠ 0 := by
                  intro hli
                  have hterm := hfnz i hi
                  rw [hfi', hli, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h.property] at hterm
                  exact hterm rfl
                have hdpos : 0 < (l i).degree := Nat.pos_of_ne_zero (by
                  intro hz
                  exact hli ((Finsupp.degree_eq_zero_iff _).mp hz))
                simpa [hfi] using (Nat.succ_le_of_lt hdpos)
            _ = s.card + d.degree := by
              rw [Finset.sum_add_distrib, hdegree]
              rw [Finset.sum_boole]
              rfl
        exact (Nat.not_lt_of_ge (hcount.trans (Nat.add_le_add_right hs_bound _))) hr
      have ordinary_vanish (g : MvPowerSeries I K) (hg : MvPowerSeries.constantCoeff g = 0)
          (d : I →₀ ℕ) (r : ℕ) (hr : d.degree < r) : MvPowerSeries.coeff d (g ^ r) = 0 := by
        apply MvPowerSeries.coeff_of_lt_order
        exact lt_of_lt_of_le (by exact_mod_cast hr)
          (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero r hg)
      have ordinary_formula (g : MvPowerSeries I K) (hg : MvPowerSeries.constantCoeff g = 0)
          (d : I →₀ ℕ) (L : ℕ) (hL : d.degree < L) :
          MvPowerSeries.coeff d (PowerSeries.subst g (PowerSeries.exp K)) =
            ∑ r ∈ Finset.range L,
              PowerSeries.coeff r (PowerSeries.exp K) * MvPowerSeries.coeff d (g ^ r) := by
        rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hg)]
        simp only [smul_eq_mul]
        apply finsum_eq_sum_of_support_subset
        intro r hr
        apply Finset.mem_coe.mpr
        apply Finset.mem_range.mpr
        by_contra hnot
        have hv := ordinary_vanish g hg d r (hL.trans_le (Nat.le_of_not_gt hnot))
        exact hr (by simp [hv])
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · intro h δ d
        exact ⟨N δ + d.degree, joint_vanish h δ d, rfl⟩
      · intro g hg d
        exact ⟨ordinary_vanish g hg d, ordinary_formula g hg d _ (Nat.lt_succ_self _)⟩
      · intro h
        let q₀ := Classical.choose (ESeries.exponentZeroRingHom (K := K) energy positive)
        let π := MvPowerSeries.map (σ := I) q₀
        have hq : ∀ a, q₀ a = a.coeff 0 :=
          Classical.choose_spec (ESeries.exponentZeroRingHom (K := K) energy positive)
        have hzero : MvPowerSeries.constantCoeff (π h.val) = 0 := by
          rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map, hq]
          exact h.property
        refine ⟨hzero, ?_⟩
        apply MvPowerSeries.ext
        intro d
        change MvPowerSeries.coeff d (π (energyFilteredFormalExponential h)) =
            MvPowerSeries.coeff d (PowerSeries.subst (π h.val) (PowerSeries.exp K))
        rw [MvPowerSeries.coeff_map, hq]
        change (∑ r ∈ Finset.range (N 0 + d.degree + 1),
          PowerSeries.coeff r (PowerSeries.exp K) *
            (MvPowerSeries.coeff d (h.val ^ r)).coeff 0) = _
        rw [ordinary_formula (π h.val) hzero d (N 0 + d.degree + 1)
          (Nat.lt_succ_of_le (Nat.le_add_left _ _))]
        apply Finset.sum_congr rfl
        intro r _
        congr 1
        calc
          (MvPowerSeries.coeff d (h.val ^ r)).coeff 0 = q₀ (MvPowerSeries.coeff d (h.val ^ r)) :=
            (hq _).symm
          _ = MvPowerSeries.coeff d (π (h.val ^ r)) := (MvPowerSeries.coeff_map _ _ _).symm
          _ = MvPowerSeries.coeff d ((π h.val) ^ r) := by rw [map_pow]
  have hq : ∀ a : B, q a = a.coeff 0 :=
    Classical.choose_spec (ESeries.exponentZeroRingHom (K := K) energy positive)
  rcases old with ⟨hS, hT, hMap⟩
  dsimp only
  refine And.intro hq ?_
  refine Exists.intro expS ?_
  refine Exists.intro expT ?_
  refine And.intro ?_ ?_
  · intro h hh β d
    have hh' : (MvPowerSeries.constantCoeff h).coeff 0 = 0 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hh
    let hs : {h : MvPowerSeries I B // (MvPowerSeries.constantCoeff h).coeff 0 = 0} := ⟨h, hh'⟩
    obtain ⟨L, hvan, hform⟩ := hS hs β d
    refine ⟨L + 1, ?_, ?_⟩
    · intro r hr
      apply hvan
      omega
    · simp only [expS, dite_eq_left hh']
      simpa [mul_comm] using hform
  · refine And.intro ?_ ?_
    · intro g hg d
      obtain ⟨hvan, hform⟩ := hT g hg d
      refine ⟨d.degree + 1, ?_, ?_⟩
      · intro r hr
        exact hvan r (by omega)
      · simp only [expT, dite_eq_left hg]
        simpa [mul_comm] using hform
    · intro h hh
      have hh' : (MvPowerSeries.constantCoeff h).coeff 0 = 0 := by
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact hh
      let hs : {h : MvPowerSeries I B // (MvPowerSeries.constantCoeff h).coeff 0 = 0} := ⟨h, hh'⟩
      have hcompat := hMap hs
      rcases hcompat with ⟨hzero, hcomm⟩
      refine ⟨hzero, ?_⟩
      have hzero' : MvPowerSeries.coeff 0 (MvPowerSeries.map q h) = 0 := by
        change MvPowerSeries.constantCoeff (MvPowerSeries.map q h) = 0 at hzero
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at hzero
        exact hzero
      simp only [expS, dite_eq_left hh']
      change MvPowerSeries.map q (energyFilteredFormalExponential hs) =
        (if hhT : MvPowerSeries.coeff (0 : I →₀ ℕ) (MvPowerSeries.map q h) = 0 then
          PowerSeries.subst (MvPowerSeries.map q h) (PowerSeries.exp K) else 0)
      rw [dite_eq_left hzero']
      exact hcomm

