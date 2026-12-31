module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.least_energy_injectivity.least_energy_coefficient_formula.constant_term_formal_exponential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.least_energy_injectivity.least_support_exists
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.MvPowerSeries.Inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.least_energy_injectivity.least_energy_coefficient_formula.least_energy_monomial_selection.pair_selection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.well_defined_ring_homomorphism_public.well_defined_ring_homomorphism

public section

open MvPowerSeries

/- The energy-finite polynomial carrier is TauCeti's Novikov series with
multivariate polynomial coefficients.  The target uses TauCeti's Novikov
series and the multivariate power-series carriers. -/
@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.least_energy_injectivity.least_energy_coefficient_formula"]
theorem least_energy_coefficient_formula
    {M K ι : Type*} [AddCommMonoid M] [Field K] [CharZero K]
    [Algebra ℂ K] [Fintype ι]
    (energy : M →+ ℝ)
    (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
    (finite_energy_sublevels : ∀ E : ℝ, {β : M | energy β ≤ E}.Finite)
    (x₀ : ι → TauCeti.NovikovSeries K M energy)
    (f : TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy)
    (β : M)
    (hleast : ∀ γ : M, f.coeff γ ≠ 0 → energy β ≤ energy γ)
    {n : ℕ}
    (a : Fin n → ℂ)
    (c : Fin n → (M →+ ℂ))
    (d₀ : Fin n → TauCeti.NovikovSeries K M energy)
    (hd₀ : ∀ i, (d₀ i).coeff 0 = algebraMap ℂ K (a i)) :
    let B := TauCeti.NovikovSeries K M energy
    let Ψ : RingHom
        (TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy)
        (MvPowerSeries (ι ⊕ Fin n) B) := Classical.choose
      ((well_defined_ring_homomorphism energy positive finite_energy_sublevels
        n x₀ d₀ a hd₀ c).2)
    let expT : MvPowerSeries (Fin n) K → MvPowerSeries (Fin n) K := Classical.choose (Classical.choose_spec
      (constant_term_formal_exponential energy positive finite_energy_sublevels).2)
    let pβ : MvPowerSeries (ι ⊕ Fin n) K :=
      MvPolynomial.aeval
        (fun i => MvPowerSeries.C ((x₀ i).coeff 0) + MvPowerSeries.X (Sum.inl i))
        ((f.coeff β).map (algebraMap ℂ K))
    (fun m => (MvPowerSeries.coeff m (Ψ f)).coeff β) =
      pβ * MvPowerSeries.C (algebraMap ℂ K (Complex.exp (∑ i, a i * c i β))) *
        MvPowerSeries.rename Sum.inr
          (expT (∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
            MvPowerSeries.X i)) := by
  classical
  intro B Ψ expT pβ
  have hΨspec := Classical.choose_spec
    ((well_defined_ring_homomorphism energy positive finite_energy_sublevels
      n x₀ d₀ a hd₀ c).2)
  dsimp only at hΨspec
  funext m
  have hcollapse : (MvPowerSeries.coeff m (Ψ f)).coeff β =
      TauCeti.NovikovSeries.coeff (MvPowerSeries.coeff m
        (MvPolynomial.eval₂ ((MvPowerSeries.C (σ := ι ⊕ Fin n)).comp
            (algebraMap ℂ B))
          (fun i => MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i)) (f.coeff β) *
        MvPowerSeries.rename (Sum.inr : Fin n → ι ⊕ Fin n) (MvPowerSeries.C (algebraMap ℂ B
            (Complex.exp (∑ i, a i * c i β))) *
          (HodgeAtoms.center_maps_formal_exp (K := K) energy positive n).choose
            (∑ i, (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) + MvPowerSeries.X i) *
              MvPowerSeries.C (algebraMap ℂ B (c i β)))))) 0 := by
    have hΨ : (MvPowerSeries.coeff m (Ψ f)).coeff β =
        ∑ γ ∈ (finite_energy_sublevels (energy β)).toFinset,
          TauCeti.NovikovSeries.coeff (MvPowerSeries.coeff m
            (MvPowerSeries.C (TauCeti.NovikovSeries.single γ (1 : K)) *
              (MvPolynomial.eval₂ ((MvPowerSeries.C (σ := ι ⊕ Fin n)).comp
                  (algebraMap ℂ B))
                (fun i => MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i)) (f.coeff γ) *
              MvPowerSeries.rename (Sum.inr : Fin n → ι ⊕ Fin n) (MvPowerSeries.C (algebraMap ℂ B
                  (Complex.exp (∑ i, a i * c i γ))) *
                (HodgeAtoms.center_maps_formal_exp (K := K) energy positive n).choose
                  (∑ i, (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) + MvPowerSeries.X i) *
                    MvPowerSeries.C (algebraMap ℂ B (c i γ))))))) β := hΨspec f β m
    rw [hΨ]
    simp only [MvPowerSeries.coeff_C_mul]
    have henergy_nonneg : ∀ δ : M, 0 ≤ energy δ := by
      intro δ
      rcases eq_or_ne δ 0 with rfl | h
      · simp
      · exact (positive δ h).le
    have henergy_le : ∀ u v : M, u + v = β → energy u ≤ energy β := by
      intro u v huv
      have h : energy u + energy v = energy β := by
        rw [← energy.map_add, huv]
      have hv := henergy_nonneg v
      linarith
    have hS : ∀ δ : M, energy δ ≤ energy β →
        δ ∈ (finite_energy_sublevels (energy β)).toFinset := by
      intro δ h
      exact (finite_energy_sublevels _).mem_toFinset.mpr h
    have hT : ∀ γ : M, γ ∈ (finite_energy_sublevels (energy β)).toFinset →
        ∀ y : TauCeti.NovikovSeries K M energy,
        TauCeti.NovikovSeries.coeff ((TauCeti.NovikovSeries.single γ (1 : K) :
            TauCeti.NovikovSeries K M energy) * y) β =
        ∑ p ∈ ((finite_energy_sublevels (energy β)).toFinset ×ˢ
          (finite_energy_sublevels (energy β)).toFinset).filter (fun p => p.1 + p.2 = β),
          TauCeti.NovikovSeries.coeff (TauCeti.NovikovSeries.single γ (1 : K) :
            TauCeti.NovikovSeries K M energy) p.1 * y.coeff p.2 := by
      intro γ hγ y
      apply TauCeti.NovikovSeries.coeff_mul_eq_sum
      · intro p hp
        exact (Finset.mem_filter.mp hp).2
      · intro u v huv hu hv
        have hγu : u = γ := by
          by_contra hne
          exact hu (TauCeti.NovikovSeries.coeff_single_of_ne hne (1 : K))
        have huS : u ∈ (finite_energy_sublevels (energy β)).toFinset := by
          rw [hγu]
          exact hγ
        have hvS : v ∈ (finite_energy_sublevels (energy β)).toFinset :=
          hS v (henergy_le v u ((add_comm v u).trans huv))
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huS, hvS⟩, huv⟩
    have hsum : ∑ γ ∈ (finite_energy_sublevels (energy β)).toFinset,
        TauCeti.NovikovSeries.coeff ((TauCeti.NovikovSeries.single γ (1 : K) :
            TauCeti.NovikovSeries K M energy) *
          MvPowerSeries.coeff m (MvPolynomial.eval₂ ((MvPowerSeries.C (σ := ι ⊕ Fin n)).comp
              (algebraMap ℂ B))
            (fun i => MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i)) (f.coeff γ) *
          MvPowerSeries.rename (Sum.inr : Fin n → ι ⊕ Fin n) (MvPowerSeries.C (algebraMap ℂ B
              (Complex.exp (∑ i, a i * c i γ))) *
            (HodgeAtoms.center_maps_formal_exp (K := K) energy positive n).choose
              (∑ i, (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) + MvPowerSeries.X i) *
                MvPowerSeries.C (algebraMap ℂ B (c i γ)))))) β =
      ∑ p ∈ ((finite_energy_sublevels (energy β)).toFinset ×ˢ
          (finite_energy_sublevels (energy β)).toFinset).filter (fun p => p.1 + p.2 = β),
        ∑ γ ∈ (finite_energy_sublevels (energy β)).toFinset,
          TauCeti.NovikovSeries.coeff (TauCeti.NovikovSeries.single γ (1 : K) :
            TauCeti.NovikovSeries K M energy) p.1 *
            TauCeti.NovikovSeries.coeff (MvPowerSeries.coeff m (MvPolynomial.eval₂
              ((MvPowerSeries.C (σ := ι ⊕ Fin n)).comp (algebraMap ℂ B))
              (fun i => MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i)) (f.coeff γ) *
              MvPowerSeries.rename (Sum.inr : Fin n → ι ⊕ Fin n) (MvPowerSeries.C (algebraMap ℂ B
                  (Complex.exp (∑ i, a i * c i γ))) *
                (HodgeAtoms.center_maps_formal_exp (K := K) energy positive n).choose
                  (∑ i, (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) + MvPowerSeries.X i) *
                    MvPowerSeries.C (algebraMap ℂ B (c i γ)))))) p.2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro γ hγ
      exact hT γ hγ _
    rw [hsum]
    have hinner : ∀ p ∈ ((finite_energy_sublevels (energy β)).toFinset ×ˢ
          (finite_energy_sublevels (energy β)).toFinset).filter (fun p => p.1 + p.2 = β),
        ∑ γ ∈ (finite_energy_sublevels (energy β)).toFinset,
          TauCeti.NovikovSeries.coeff (TauCeti.NovikovSeries.single γ (1 : K) :
            TauCeti.NovikovSeries K M energy) p.1 *
            TauCeti.NovikovSeries.coeff (MvPowerSeries.coeff m (MvPolynomial.eval₂
              ((MvPowerSeries.C (σ := ι ⊕ Fin n)).comp (algebraMap ℂ B))
              (fun i => MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i)) (f.coeff γ) *
              MvPowerSeries.rename (Sum.inr : Fin n → ι ⊕ Fin n) (MvPowerSeries.C (algebraMap ℂ B
                  (Complex.exp (∑ i, a i * c i γ))) *
                (HodgeAtoms.center_maps_formal_exp (K := K) energy positive n).choose
                  (∑ i, (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) + MvPowerSeries.X i) *
                    MvPowerSeries.C (algebraMap ℂ B (c i γ)))))) p.2 =
        TauCeti.NovikovSeries.coeff (MvPowerSeries.coeff m (MvPolynomial.eval₂
              ((MvPowerSeries.C (σ := ι ⊕ Fin n)).comp (algebraMap ℂ B))
              (fun i => MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i)) (f.coeff p.1) *
              MvPowerSeries.rename (Sum.inr : Fin n → ι ⊕ Fin n) (MvPowerSeries.C (algebraMap ℂ B
                  (Complex.exp (∑ i, a i * c i p.1))) *
                (HodgeAtoms.center_maps_formal_exp (K := K) energy positive n).choose
                  (∑ i, (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) + MvPowerSeries.X i) *
                    MvPowerSeries.C (algebraMap ℂ B (c i p.1)))))) p.2 := by
      intro p hp
      have hpS : p.1 ∈ (finite_energy_sublevels (energy β)).toFinset := by
        have := (Finset.mem_filter.mp hp).1
        exact (Finset.mem_product.mp this).1
      rw [Finset.sum_eq_single p.1]
      · rw [TauCeti.NovikovSeries.coeff_single_same, one_mul]
      · intro γ _ hne
        rw [TauCeti.NovikovSeries.coeff_single_of_ne (fun h => hne h.symm) (1 : K), zero_mul]
      · intro hmem
        exact (hmem hpS).elim
    rw [Finset.sum_congr rfl hinner]
    have hβS : β ∈ (finite_energy_sublevels (energy β)).toFinset :=
      hS β le_rfl
    have h0S : (0 : M) ∈ (finite_energy_sublevels (energy β)).toFinset := by
      apply hS
      rw [map_zero]
      exact henergy_nonneg β
    have hmemT : (β, 0) ∈ ((finite_energy_sublevels (energy β)).toFinset ×ˢ
          (finite_energy_sublevels (energy β)).toFinset).filter (fun p => p.1 + p.2 = β) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hβS, h0S⟩, by simp⟩
    refine Finset.sum_eq_single (β, 0) ?_ ?_
    · intro p hp hpne
      have hpT := (Finset.mem_filter.mp hp).2
      have hpS := (Finset.mem_filter.mp hp).1
      have hp1S : p.1 ∈ (finite_energy_sublevels (energy β)).toFinset :=
        (Finset.mem_product.mp hpS).1
      by_cases hf0 : f.coeff p.1 = 0
      · have hY0 : MvPolynomial.eval₂ ((MvPowerSeries.C (σ := ι ⊕ Fin n)).comp
              (algebraMap ℂ B))
            (fun i => MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i)) (f.coeff p.1) *
            MvPowerSeries.rename (Sum.inr : Fin n → ι ⊕ Fin n) (MvPowerSeries.C (algebraMap ℂ B
                (Complex.exp (∑ i, a i * c i p.1))) *
              (HodgeAtoms.center_maps_formal_exp (K := K) energy positive n).choose
                (∑ i, (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) + MvPowerSeries.X i) *
                  MvPowerSeries.C (algebraMap ℂ B (c i p.1)))) = 0 := by
          simp [hf0]
        rw [hY0]
        simp
      · have hle : energy β ≤ energy p.1 := hleast p.1 hf0
        have hps := HodgeAtoms.Nodes.pair_selection (fun m => energy m) energy.map_zero
          (fun δ ε => energy.map_add δ ε) positive β p.1 p.2 hle hpT
        obtain ⟨h20, h1β⟩ := hps
        exact (hpne (Prod.ext_iff.mpr ⟨h1β, h20⟩)).elim
    · intro hmem
      exact (hmem hmemT).elim
  rw [hcollapse]
  have hq0 : ∀ a : B, Classical.choose (HodgeAtoms.ESeries.exponentZeroRingHom energy positive) a = a.coeff 0 :=
    Classical.choose_spec (HodgeAtoms.ESeries.exponentZeroRingHom energy positive)
  have hπ : MvPowerSeries.map (Classical.choose (HodgeAtoms.ESeries.exponentZeroRingHom energy positive))
        (MvPolynomial.eval₂ ((MvPowerSeries.C (σ := ι ⊕ Fin n)).comp
            (algebraMap ℂ B))
          (fun i => MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i)) (f.coeff β) *
        MvPowerSeries.rename (Sum.inr : Fin n → ι ⊕ Fin n) (MvPowerSeries.C (algebraMap ℂ B
            (Complex.exp (∑ i, a i * c i β))) *
          (HodgeAtoms.center_maps_formal_exp (K := K) energy positive n).choose
            (∑ i, (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) + MvPowerSeries.X i) *
              MvPowerSeries.C (algebraMap ℂ B (c i β))))) =
      pβ * MvPowerSeries.C (algebraMap ℂ K (Complex.exp (∑ i, a i * c i β))) *
        MvPowerSeries.rename (Sum.inr : Fin n → ι ⊕ Fin n)
          (expT (∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
            MvPowerSeries.X i)) := by
    rw [map_mul, mul_assoc]
    have hP : MvPowerSeries.map (Classical.choose (HodgeAtoms.ESeries.exponentZeroRingHom energy positive))
          (MvPolynomial.eval₂ ((MvPowerSeries.C (σ := ι ⊕ Fin n)).comp
              (algebraMap ℂ B))
            (fun i => MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i)) (f.coeff β)) = pβ := by
      have hgen : ∀ p : MvPolynomial ι ℂ,
          MvPowerSeries.map (Classical.choose (HodgeAtoms.ESeries.exponentZeroRingHom energy positive))
            (MvPolynomial.eval₂ ((MvPowerSeries.C (σ := ι ⊕ Fin n)).comp (algebraMap ℂ B))
              (fun i => MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i)) p) =
          MvPolynomial.aeval (fun i => MvPowerSeries.C ((x₀ i).coeff 0) + MvPowerSeries.X (Sum.inl i))
            ((MvPolynomial.map (algebraMap ℂ K)) p) := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C s =>
          have h1 : (algebraMap ℂ B s).coeff 0 = algebraMap ℂ K s := by
            show (TauCeti.NovikovSeries.single (0 : M) (algebraMap ℂ K s)).coeff 0 = _
            exact TauCeti.NovikovSeries.coeff_single_same _ _
          rw [MvPolynomial.eval₂_C, RingHom.comp_apply, MvPowerSeries.map_C, hq0, h1,
            MvPolynomial.map_C, MvPolynomial.aeval_C, ← MvPowerSeries.c_eq_algebraMap]
        | add p q hp hq =>
          simp [hp, hq]
        | mul_X p i hp =>
          simp [hp]
          exact Or.inl (hq0 (x₀ i))
      exact hgen (f.coeff β)
    have hD : MvPowerSeries.map (Classical.choose (HodgeAtoms.ESeries.exponentZeroRingHom energy positive))
          (MvPowerSeries.rename (Sum.inr : Fin n → ι ⊕ Fin n) (MvPowerSeries.C (algebraMap ℂ B
              (Complex.exp (∑ i, a i * c i β))) *
            (HodgeAtoms.center_maps_formal_exp (K := K) energy positive n).choose
              (∑ i, (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) + MvPowerSeries.X i) *
                MvPowerSeries.C (algebraMap ℂ B (c i β))))) =
        MvPowerSeries.C (algebraMap ℂ K (Complex.exp (∑ i, a i * c i β))) *
          MvPowerSeries.rename (Sum.inr : Fin n → ι ⊕ Fin n)
            (expT (∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
              MvPowerSeries.X i)) := by
      rw [← MvPowerSeries.rename_map, map_mul, MvPowerSeries.map_C]
      have hscalar : Classical.choose (HodgeAtoms.ESeries.exponentZeroRingHom energy positive)
          (algebraMap ℂ B (Complex.exp (∑ i, a i * c i β))) =
          algebraMap ℂ K (Complex.exp (∑ i, a i * c i β)) := by
        rw [hq0]
        show (TauCeti.NovikovSeries.single (0 : M)
          (algebraMap ℂ K (Complex.exp (∑ i, a i * c i β)))).coeff 0 = _
        exact TauCeti.NovikovSeries.coeff_single_same _ _
      have hu : MvPowerSeries.map (Classical.choose (HodgeAtoms.ESeries.exponentZeroRingHom energy positive))
            (∑ i, (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) + MvPowerSeries.X i) *
              MvPowerSeries.C (algebraMap ℂ B (c i β))) =
          ∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
            MvPowerSeries.X i := by
        have hqeq : ∀ i, Classical.choose (HodgeAtoms.ESeries.exponentZeroRingHom energy positive)
            (d₀ i - algebraMap ℂ B (a i)) = 0 := by
          intro i
          rw [hq0]
          have h1 : (d₀ i).coeff 0 = algebraMap ℂ K (a i) := hd₀ i
          have h2 : (algebraMap ℂ B (a i)).coeff 0 = algebraMap ℂ K (a i) := by
            show (TauCeti.NovikovSeries.single (0 : M) (algebraMap ℂ K (a i))).coeff 0 = _
            exact TauCeti.NovikovSeries.coeff_single_same _ _
          show (d₀ i).coeff 0 - (algebraMap ℂ B (a i)).coeff 0 = 0
          rw [h1, h2, sub_self]
        have hc : ∀ i, Classical.choose (HodgeAtoms.ESeries.exponentZeroRingHom energy positive)
            (algebraMap ℂ B (c i β)) = algebraMap ℂ K (c i β) := by
          intro i
          rw [hq0]
          show (TauCeti.NovikovSeries.single (0 : M) (algebraMap ℂ K (c i β))).coeff 0 = _
          exact TauCeti.NovikovSeries.coeff_single_same _ _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X, MvPowerSeries.map_C,
          hqeq i, hc i, map_zero, zero_add, mul_comm]
      have hExp : MvPowerSeries.map (Classical.choose (HodgeAtoms.ESeries.exponentZeroRingHom energy positive))
            ((HodgeAtoms.center_maps_formal_exp (K := K) energy positive n).choose
              (∑ i, (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) + MvPowerSeries.X i) *
                MvPowerSeries.C (algebraMap ℂ B (c i β)))) =
          expT (∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
            MvPowerSeries.X i) := by
        have h0u : (MvPowerSeries.coeff (0 : Fin n →₀ ℕ)
              (∑ i, (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) + MvPowerSeries.X i) *
                MvPowerSeries.C (algebraMap ℂ B (c i β)))).coeff 0 = 0 := by
          have h1 := MvPowerSeries.coeff_map
            (Classical.choose (HodgeAtoms.ESeries.exponentZeroRingHom energy positive))
            (0 : Fin n →₀ ℕ)
            (∑ i, (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) + MvPowerSeries.X i) *
              MvPowerSeries.C (algebraMap ℂ B (c i β)))
          rw [hu] at h1
          have h2 : MvPowerSeries.coeff (0 : Fin n →₀ ℕ)
              (∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
                MvPowerSeries.X i) = 0 := by
            simp
          rw [h2, hq0] at h1
          exact h1.symm
        have hg0 : MvPowerSeries.coeff (0 : Fin n →₀ ℕ)
            (∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
              MvPowerSeries.X i) = 0 := by
          simp
        have hExpSpec := (HodgeAtoms.center_maps_formal_exp (K := K) energy positive n).choose_spec
        have hB := (Classical.choose_spec
          (Classical.choose_spec
            (constant_term_formal_exponential (K := K) (I := Fin n) energy positive finite_energy_sublevels).2)).2.1
        apply MvPowerSeries.ext
        intro J
        rw [MvPowerSeries.coeff_map, hq0]
        obtain ⟨N1, hVan1, hForm1⟩ := hExpSpec.1
          (∑ i, (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) + MvPowerSeries.X i) *
            MvPowerSeries.C (algebraMap ℂ B (c i β))) h0u 0 J
        obtain ⟨N2, hVan2, hForm2⟩ := hB _ hg0 J
        have hpow : ∀ r : ℕ,
            (MvPowerSeries.coeff J ((∑ i, (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) + MvPowerSeries.X i) *
              MvPowerSeries.C (algebraMap ℂ B (c i β))) ^ r)).coeff 0 =
            MvPowerSeries.coeff J ((∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
              MvPowerSeries.X i) ^ r) := by
          intro r
          rw [← hq0, ← MvPowerSeries.coeff_map, map_pow, hu]
        rw [hForm1, hForm2]
        have hN1N : N1 ≤ max N1 N2 := le_max_left _ _
        have hN2N : N2 ≤ max N1 N2 := le_max_right _ _
        have hE1 : (∑ r ∈ Finset.range N1,
              (MvPowerSeries.coeff J ((∑ i, (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) +
                MvPowerSeries.X i) * MvPowerSeries.C (algebraMap ℂ B (c i β))) ^ r)).coeff 0 *
                ((Nat.factorial r : K)⁻¹)) =
            ∑ r ∈ Finset.range (max N1 N2),
              (MvPowerSeries.coeff J ((∑ i, (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) +
                MvPowerSeries.X i) * MvPowerSeries.C (algebraMap ℂ B (c i β))) ^ r)).coeff 0 *
                ((Nat.factorial r : K)⁻¹) := by
          apply Finset.sum_subset
          intro r hr
          exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hr) hN1N)
          intro r _ hnr
          have hr : N1 ≤ r := by
            simpa [Finset.mem_range, not_lt] using hnr
          rw [hVan1 r hr, zero_mul]
        have hE2 : (∑ r ∈ Finset.range N2,
              MvPowerSeries.coeff J ((∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
                MvPowerSeries.X i) ^ r) * ((Nat.factorial r : K)⁻¹)) =
            ∑ r ∈ Finset.range (max N1 N2),
              MvPowerSeries.coeff J ((∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
                MvPowerSeries.X i) ^ r) * ((Nat.factorial r : K)⁻¹) := by
          apply Finset.sum_subset
          intro r hr
          exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hr) hN2N)
          intro r _ hnr
          have hr : N2 ≤ r := by
            simpa [Finset.mem_range, not_lt] using hnr
          rw [hVan2 r hr, zero_mul]
        rw [hE1, hE2]
        apply Finset.sum_congr rfl
        intro r _
        rw [hpow r]
      rw [hscalar, hExp, map_mul, MvPowerSeries.rename_C]
    rw [hP, hD]
  have hmap : MvPowerSeries.coeff m (MvPowerSeries.map
        (Classical.choose (HodgeAtoms.ESeries.exponentZeroRingHom energy positive))
        (MvPolynomial.eval₂ ((MvPowerSeries.C (σ := ι ⊕ Fin n)).comp (algebraMap ℂ B))
          (fun i => MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i)) (f.coeff β) *
        MvPowerSeries.rename (Sum.inr : Fin n → ι ⊕ Fin n) (MvPowerSeries.C (algebraMap ℂ B
            (Complex.exp (∑ i, a i * c i β))) *
          (HodgeAtoms.center_maps_formal_exp (K := K) energy positive n).choose
            (∑ i, (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) + MvPowerSeries.X i) *
              MvPowerSeries.C (algebraMap ℂ B (c i β)))))) =
      TauCeti.NovikovSeries.coeff (MvPowerSeries.coeff m
        (MvPolynomial.eval₂ ((MvPowerSeries.C (σ := ι ⊕ Fin n)).comp (algebraMap ℂ B))
          (fun i => MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i)) (f.coeff β) *
        MvPowerSeries.rename (Sum.inr : Fin n → ι ⊕ Fin n) (MvPowerSeries.C (algebraMap ℂ B
            (Complex.exp (∑ i, a i * c i β))) *
          (HodgeAtoms.center_maps_formal_exp (K := K) energy positive n).choose
            (∑ i, (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) + MvPowerSeries.X i) *
              MvPowerSeries.C (algebraMap ℂ B (c i β)))))) 0 := by
    rw [MvPowerSeries.coeff_map, hq0]
  rw [← hmap, hπ]
  rfl

/- The recentered map is the substitution homomorphism constructed from the
   exponential weight character. -/
@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.least_energy_injectivity"]
theorem least_energy_injectivity
    {M K ι : Type*} [AddCommMonoid M] [Field K] [CharZero K]
    [Algebra ℂ K] [Fintype ι]
    (energy : M →+ ℝ)
    (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
    (finite_energy_sublevels : ∀ E : ℝ, {β : M | energy β ≤ E}.Finite)
    (n : ℕ)
    (x₀ : ι → TauCeti.NovikovSeries K M energy)
    (a : Fin n → ℂ)
    (c : Fin n → (M →+ ℂ))
    (d₀ : Fin n → TauCeti.NovikovSeries K M energy)
    (hd₀ : ∀ i, (d₀ i).coeff 0 = algebraMap ℂ K (a i)) :
    let B := TauCeti.NovikovSeries K M energy
    let q : Fin n → B := fun i =>
      d₀ i - algebraMap ℂ B (a i)
    let Exp (h : MvPowerSeries (Fin n) B) : MvPowerSeries (Fin n) B :=
      (HodgeAtoms.center_maps_formal_exp (K := K) energy positive n).choose h
    let F (γ : M) : MvPowerSeries (Fin n) B :=
      MvPowerSeries.C (algebraMap ℂ B (Complex.exp (∑ i, a i * c i γ))) *
        Exp (∑ i, (MvPowerSeries.C (q i) + MvPowerSeries.X i) *
          MvPowerSeries.C (algebraMap ℂ B (c i γ)))
    let expT : MvPowerSeries (Fin n) K → MvPowerSeries (Fin n) K := Classical.choose (Classical.choose_spec
      (constant_term_formal_exponential energy positive finite_energy_sublevels).2)
    let Ψ : RingHom
        (TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy)
        (MvPowerSeries (ι ⊕ Fin n) B) := Classical.choose
      ((well_defined_ring_homomorphism energy positive finite_energy_sublevels
        n x₀ d₀ a hd₀ c).2)
    Function.Injective Ψ := by
  classical
  intro B q Exp F expT Ψ
  have hker : ∀ f : TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy, Ψ f = 0 → f = 0 := by
    intro f hΨ
    by_contra hf
    have hsupp : ({γ : M | f.coeff γ ≠ 0}).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      apply hf
      have hzero : ∀ γ : M, f.coeff γ = 0 := by
        intro γ
        by_contra hγ
        have : γ ∈ ({γ : M | f.coeff γ ≠ 0} : Set M) := hγ
        rw [h] at this
        exact this
      apply TauCeti.NovikovSeries.ext
      intro γ
      rw [hzero γ]
      rfl
    obtain ⟨β, hβ, hleast⟩ := HodgeAtoms.Nodes.least_support_exists (fun γ => energy γ)
      (fun α δ => energy.map_add α δ) energy.map_zero positive finite_energy_sublevels
      {γ : M | f.coeff γ ≠ 0} hsupp
    have hβ' : f.coeff β ≠ 0 := hβ
    have hcoeff := least_energy_coefficient_formula energy positive finite_energy_sublevels x₀ f β
      (fun γ hγ => hleast γ hγ) a c d₀ hd₀
    dsimp only at hcoeff
    have hPne : (MvPolynomial.aeval
          (fun i => MvPowerSeries.C ((x₀ i).coeff 0) + MvPowerSeries.X (Sum.inl i))
          ((f.coeff β).map (algebraMap ℂ K)) : MvPowerSeries (ι ⊕ Fin n) K) ≠ 0 := by
      have hInj : Function.Injective (algebraMap ℂ K : ℂ →+* K) := (algebraMap ℂ K).injective
      have hmapne : (f.coeff β).map (algebraMap ℂ K) ≠ 0 := by
        have hinj := MvPolynomial.map_injective (σ := ι) (algebraMap ℂ K) hInj
        have hne := hinj.ne hβ'
        simpa using hne
      have htransne : MvPolynomial.aeval
          (fun i => MvPolynomial.C ((x₀ i).coeff 0) + MvPolynomial.X i)
          ((f.coeff β).map (algebraMap ℂ K)) ≠ 0 := by
        intro hzero
        have hcomp : (MvPolynomial.aeval
              (fun i => MvPolynomial.C (-(x₀ i).coeff 0) + MvPolynomial.X i)).comp
            (MvPolynomial.aeval
              (fun i => MvPolynomial.C ((x₀ i).coeff 0) + MvPolynomial.X i)) =
            AlgHom.id K _ := by
          apply MvPolynomial.algHom_ext
          intro i
          simp
        have hp0 : (f.coeff β).map (algebraMap ℂ K) = 0 := by
          have h1 : ((MvPolynomial.aeval
                (fun i => MvPolynomial.C (-(x₀ i).coeff 0) + MvPolynomial.X i)).comp
              (MvPolynomial.aeval
                (fun i => MvPolynomial.C ((x₀ i).coeff 0) + MvPolynomial.X i)))
              ((f.coeff β).map (algebraMap ℂ K)) = 0 := by
            rw [AlgHom.comp_apply, hzero, map_zero]
          rw [hcomp] at h1
          simpa using h1
        exact hmapne hp0
      have heq : (MvPolynomial.aeval
            (fun i => MvPowerSeries.C ((x₀ i).coeff 0) + MvPowerSeries.X (Sum.inl i)) :
            MvPolynomial ι K →ₐ[K] MvPowerSeries (ι ⊕ Fin n) K) =
          ((MvPolynomial.coeToMvPowerSeries.algHom K).comp
            ((MvPolynomial.rename Sum.inl).comp
              (MvPolynomial.aeval
                (fun i => MvPolynomial.C ((x₀ i).coeff 0) + MvPolynomial.X i)))) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp
      intro hzero
      have h1 : ((MvPolynomial.coeToMvPowerSeries.algHom K).comp
            ((MvPolynomial.rename (Sum.inl : ι → ι ⊕ Fin n)).comp
              (MvPolynomial.aeval
                (fun i => MvPolynomial.C ((x₀ i).coeff 0) + MvPolynomial.X i))))
          ((f.coeff β).map (algebraMap ℂ K)) = 0 := by
        rw [← heq]
        exact hzero
      have h2 : ((MvPolynomial.rename (Sum.inl : ι → ι ⊕ Fin n)).comp
            (MvPolynomial.aeval
              (fun i => MvPolynomial.C ((x₀ i).coeff 0) + MvPolynomial.X i)))
          ((f.coeff β).map (algebraMap ℂ K)) = 0 := by
        have hcoe : ∀ y : MvPolynomial (ι ⊕ Fin n) K,
            (MvPolynomial.coeToMvPowerSeries.algHom K) y = (y : MvPowerSeries (ι ⊕ Fin n) K) := by
          intro y
          simp
        rw [AlgHom.comp_apply] at h1
        rw [hcoe, MvPolynomial.coe_eq_zero_iff] at h1
        exact h1
      have h3 : (MvPolynomial.aeval
            (fun i => MvPolynomial.C ((x₀ i).coeff 0) + MvPolynomial.X i))
          ((f.coeff β).map (algebraMap ℂ K)) = 0 := by
        rw [AlgHom.comp_apply, MvPolynomial.rename_eq_zero_iff_of_injective _ Sum.inl_injective] at h2
        exact h2
      exact htransne h3
    have hUne : (MvPowerSeries.C (algebraMap ℂ K (Complex.exp (∑ i, a i * c i β))) *
        MvPowerSeries.rename (Sum.inr : Fin n → ι ⊕ Fin n)
          (expT (∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
            MvPowerSeries.X i)) : MvPowerSeries (ι ⊕ Fin n) K) ≠ 0 := by
      have hExpConst : MvPowerSeries.constantCoeff
          (expT (∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
            MvPowerSeries.X i)) = 1 := by
        have hB := (Classical.choose_spec
          (Classical.choose_spec
            (constant_term_formal_exponential (K := K) (I := Fin n) energy positive finite_energy_sublevels).2)).2.1
        have hg0 : MvPowerSeries.coeff (0 : Fin n →₀ ℕ)
            (∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
              MvPowerSeries.X i) = 0 := by
          simp
        obtain ⟨N, hVan, hForm⟩ := hB _ hg0 (0 : Fin n →₀ ℕ)
        have hg0const : MvPowerSeries.constantCoeff
            (∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
              MvPowerSeries.X i) = 0 := by
          rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
          exact hg0
        have hrterm : ∀ r : ℕ, 0 < r →
            MvPowerSeries.coeff (0 : Fin n →₀ ℕ)
              ((∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
                MvPowerSeries.X i) ^ r) = 0 := by
          intro r hr
          have hconst : MvPowerSeries.constantCoeff
              ((∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
                MvPowerSeries.X i) ^ r) = 0 := by
            rw [map_pow, hg0const]
            exact zero_pow (Nat.ne_of_gt hr)
          rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at hconst
          exact hconst
        have hNpos : 0 < N := by
          by_contra h
          have hN0 : N = 0 := Nat.eq_zero_of_not_pos h
          have hv := hVan 0 (by rw [hN0])
          simp at hv
        have hCoeff0 : MvPowerSeries.coeff (0 : Fin n →₀ ℕ)
            (expT (∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
              MvPowerSeries.X i)) = 1 := by
          rw [hForm]
          rw [Finset.sum_eq_single 0]
          · simp
          · intro r hr hne
            rw [hrterm r (Nat.pos_of_ne_zero hne), zero_mul]
          · intro hmem
            have : 0 ∈ Finset.range N := Finset.mem_range.mpr hNpos
            exact (hmem this).elim
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact hCoeff0
      have hRenameConst : MvPowerSeries.constantCoeff
          (MvPowerSeries.rename (Sum.inr : Fin n → ι ⊕ Fin n)
            (expT (∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
              MvPowerSeries.X i))) = 1 := by
        rw [MvPowerSeries.constantCoeff_rename, hExpConst]
      have hScalarNe : algebraMap ℂ K (Complex.exp (∑ i, a i * c i β)) ≠ 0 := by
        intro h
        have hInj : Function.Injective (algebraMap ℂ K : ℂ →+* K) := (algebraMap ℂ K).injective
        have hZero : Complex.exp (∑ i, a i * c i β) = 0 := by
          apply hInj
          rw [h, map_zero]
        exact Complex.exp_ne_zero _ hZero
      intro hZero
      have hConst : MvPowerSeries.constantCoeff
          (MvPowerSeries.C (algebraMap ℂ K (Complex.exp (∑ i, a i * c i β))) *
          MvPowerSeries.rename (Sum.inr : Fin n → ι ⊕ Fin n)
            (expT (∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
              MvPowerSeries.X i))) =
          algebraMap ℂ K (Complex.exp (∑ i, a i * c i β)) := by
        rw [map_mul, MvPowerSeries.constantCoeff_C, hRenameConst, mul_one]
      rw [hZero, map_zero] at hConst
      exact hScalarNe hConst.symm
    have hRHSne : (MvPolynomial.aeval
          (fun i => MvPowerSeries.C ((x₀ i).coeff 0) + MvPowerSeries.X (Sum.inl i))
          ((f.coeff β).map (algebraMap ℂ K)) *
        MvPowerSeries.C (algebraMap ℂ K (Complex.exp (∑ i, a i * c i β))) *
        MvPowerSeries.rename (Sum.inr : Fin n → ι ⊕ Fin n)
          (expT (∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
            MvPowerSeries.X i)) : MvPowerSeries (ι ⊕ Fin n) K) ≠ 0 := by
      rw [mul_assoc]
      exact mul_ne_zero hPne hUne
    have hne : ∃ m : (ι ⊕ Fin n) →₀ ℕ,
        MvPowerSeries.coeff m (MvPolynomial.aeval
          (fun i => MvPowerSeries.C ((x₀ i).coeff 0) + MvPowerSeries.X (Sum.inl i))
          ((f.coeff β).map (algebraMap ℂ K)) *
        MvPowerSeries.C (algebraMap ℂ K (Complex.exp (∑ i, a i * c i β))) *
        MvPowerSeries.rename (Sum.inr : Fin n → ι ⊕ Fin n)
          (expT (∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
            MvPowerSeries.X i))) ≠ 0 := by
      by_contra h
      push_neg at h
      apply hRHSne
      apply MvPowerSeries.ext
      intro m
      exact h m
    have hzero : ∀ m : (ι ⊕ Fin n) →₀ ℕ,
        MvPowerSeries.coeff m (MvPolynomial.aeval
          (fun i => MvPowerSeries.C ((x₀ i).coeff 0) + MvPowerSeries.X (Sum.inl i))
          ((f.coeff β).map (algebraMap ℂ K)) *
        MvPowerSeries.C (algebraMap ℂ K (Complex.exp (∑ i, a i * c i β))) *
        MvPowerSeries.rename (Sum.inr : Fin n → ι ⊕ Fin n)
          (expT (∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
            MvPowerSeries.X i))) = 0 := by
      intro m
      have h1 : (MvPowerSeries.coeff m (Ψ f)).coeff β =
          MvPowerSeries.coeff m (MvPolynomial.aeval
            (fun i => MvPowerSeries.C ((x₀ i).coeff 0) + MvPowerSeries.X (Sum.inl i))
            ((f.coeff β).map (algebraMap ℂ K)) *
          MvPowerSeries.C (algebraMap ℂ K (Complex.exp (∑ i, a i * c i β))) *
          MvPowerSeries.rename (Sum.inr : Fin n → ι ⊕ Fin n)
            (expT (∑ i, MvPowerSeries.C (algebraMap ℂ K (c i β)) *
              MvPowerSeries.X i))) :=
        congrFun hcoeff m
      rw [hΨ] at h1
      simp at h1
      exact h1.symm
    obtain ⟨m, hm⟩ := hne
    exact hm (hzero m)
  intro f g hfg
  have hsub : Ψ (f - g) = 0 := by rw [map_sub, hfg, sub_self]
  have := hker (f - g) hsub
  exact sub_eq_zero.mp this

end
