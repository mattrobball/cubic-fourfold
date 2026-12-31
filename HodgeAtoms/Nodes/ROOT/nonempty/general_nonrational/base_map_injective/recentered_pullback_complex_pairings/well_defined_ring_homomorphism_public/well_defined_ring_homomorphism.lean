module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.divisor_character.formal_exp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.well_defined_ring_homomorphism.twisted_energy_completion_substitution
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.EuclideanDomain.Field
public import Mathlib.RingTheory.MvPowerSeries.Rename
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.well_defined_ring_homomorphism

public section

open MvPowerSeries


@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.well_defined_ring_homomorphism"]
theorem well_defined_ring_homomorphism
    {M K ι : Type*} [AddCommMonoid M] [Field K] [Algebra ℂ K] [Fintype ι]
    (energy : M →+ ℝ)
    (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
    (finite_energy_sublevels : ∀ E : ℝ, {β : M | energy β ≤ E}.Finite)
    (n : ℕ)
    (x₀ : ι → TauCeti.NovikovSeries K M energy)
    (d₀ : Fin n → TauCeti.NovikovSeries K M energy)
    (a : Fin n → ℂ)
    (constant_terms : ∀ i : Fin n,
      (d₀ i).coeff 0 = algebraMap ℂ K (a i))
    (c : Fin n → M →+ ℂ) :
    letI : CharZero K := Algebra.charZero_of_charZero ℂ K
    let B := TauCeti.NovikovSeries K M energy
    let S := MvPowerSeries (Fin n) B
    let u (β : M) : S :=
      ∑ i : Fin n,
        (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) + MvPowerSeries.X i) *
          MvPowerSeries.C (algebraMap ℂ B ((c i) β))
    let Exp : S → S :=
      Classical.choose (HodgeAtoms.center_maps_formal_exp energy positive n)
    let E (β : M) : S :=
      MvPowerSeries.C (algebraMap ℂ B
        (Complex.exp (∑ i : Fin n, a i * (c i) β))) * Exp (u β)
    let F (β : M) : MvPowerSeries (Fin n) B := E β
    let Q : M → B := fun β => TauCeti.NovikovSeries.single β 1
    let coeffMap : ℂ →+* B := algebraMap ℂ B
    let P : TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy → M →
        MvPowerSeries (ι ⊕ Fin n) B := fun f β =>
      MvPolynomial.eval₂ ((MvPowerSeries.C (σ := ι ⊕ Fin n)).comp coeffMap)
        (fun i => MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i))
        (f.coeff β)
    let D : M → MvPowerSeries (ι ⊕ Fin n) B := fun β =>
      MvPowerSeries.rename Sum.inr (F β)
    ((∀ (f : TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy)
        (γ : M) (m : (ι ⊕ Fin n) →₀ ℕ),
      {β : M | TauCeti.NovikovSeries.coeff
        (MvPowerSeries.coeff m (MvPowerSeries.C (Q β) * (P f β * D β))) γ ≠ 0}.Finite) ∧
      ∃ Ψ : RingHom
          (TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy)
          (MvPowerSeries (ι ⊕ Fin n) B),
        ∀ (f : TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy)
          (γ : M) (m : (ι ⊕ Fin n) →₀ ℕ),
          TauCeti.NovikovSeries.coeff (MvPowerSeries.coeff m (Ψ f)) γ =
            ∑ β ∈ (finite_energy_sublevels (energy γ)).toFinset,
              TauCeti.NovikovSeries.coeff
                (MvPowerSeries.coeff m (MvPowerSeries.C (Q β) * (P f β * D β))) γ) := by
  have : CharZero K := Algebra.charZero_of_charZero ℂ K
  let B := TauCeti.NovikovSeries K M energy
  let S := MvPowerSeries (Fin n) B
  let u (β : M) : S :=
    ∑ i : Fin n,
      (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) + MvPowerSeries.X i) *
        MvPowerSeries.C (algebraMap ℂ B ((c i) β))
  let Exp : S → S :=
    Classical.choose (@HodgeAtoms.center_maps_formal_exp M K _ _
      (Algebra.charZero_of_charZero ℂ K) energy positive n)
  let E (β : M) : S :=
    MvPowerSeries.C (algebraMap ℂ B
      (Complex.exp (∑ i : Fin n, a i * (c i) β))) * Exp (u β)
  let F (β : M) : MvPowerSeries (Fin n) B :=
    E β
  have hE := exponential_weight_character energy positive finite_energy_sublevels n d₀ a
    constant_terms c
  have hF_zero : F 0 = 1 := hE.1
  have hF_add : ∀ β γ : M, F (β + γ) = F β * F γ := by
    intro β γ
    exact hE.2 β γ
  have hsub := HodgeAtoms.ESeries.twisted_energy_completion_substitution
    energy positive finite_energy_sublevels x₀ F hF_zero hF_add
  have hP : ∀ (f : TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy) (β : M),
      (∑ j ∈ (f.coeff β).support,
        MvPowerSeries.C (algebraMap ℂ (TauCeti.NovikovSeries K M energy) ((f.coeff β).coeff j)) *
          ∏ i, (MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i)) ^ j i) =
      MvPolynomial.eval₂ ((MvPowerSeries.C (σ := ι ⊕ Fin n)).comp
        (algebraMap ℂ (TauCeti.NovikovSeries K M energy)))
        (fun i => MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i))
        (f.coeff β) := by
    intro f β
    rw [MvPolynomial.eval₂_eq']
    rfl
  have hD : ∀ (G : MvPowerSeries (Fin n) (TauCeti.NovikovSeries K M energy)),
      (fun m : (ι ⊕ Fin n) →₀ ℕ =>
        if ∀ i : ι, m (Sum.inl i) = 0 then
          MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp m).2 G
        else 0) =
      MvPowerSeries.rename Sum.inr G := by
    classical
    intro G
    apply MvPowerSeries.ext
    intro m
    by_cases hm : ∀ i : ι, m (Sum.inl i) = 0
    · have hm' : m = Finsupp.embDomain (Function.Embedding.inr : Fin n ↪ ι ⊕ Fin n)
          (Finsupp.sumFinsuppEquivProdFinsupp m).2 := by
        ext j
        cases j with
        | inl i => simp [hm i]
        | inr t =>
          rw [show (Sum.inr t : ι ⊕ Fin n) = (Function.Embedding.inr : Fin n ↪ ι ⊕ Fin n) t from rfl,
            Finsupp.embDomain_apply_self, Finsupp.snd_sumFinsuppEquivProdFinsupp]
          rfl
      calc MvPowerSeries.coeff m (fun m : (ι ⊕ Fin n) →₀ ℕ =>
              if ∀ i : ι, m (Sum.inl i) = 0 then
                MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp m).2 G
              else 0)
          = MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp m).2 G := by
            change (if _ then _ else _) = _
            simp only [hm, implies_true, ↓reduceIte]
        _ = MvPowerSeries.coeff (Finsupp.embDomain (Function.Embedding.inr : Fin n ↪ ι ⊕ Fin n)
              (Finsupp.sumFinsuppEquivProdFinsupp m).2)
              (MvPowerSeries.rename (Function.Embedding.inr : Fin n ↪ ι ⊕ Fin n) G) :=
            (MvPowerSeries.coeff_embDomain_rename _ _ _).symm
        _ = MvPowerSeries.coeff m (MvPowerSeries.rename Sum.inr G) := by
            rw [← hm']
            rfl
    · rw [MvPowerSeries.coeff_rename_eq_zero]
      · change (if _ then _ else _) = _
        simp only [hm, ↓reduceIte]
      · rintro ⟨x, hx⟩
        apply hm
        intro i
        rw [← hx]
        exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨t, ht⟩; cases ht)
  rcases hsub with ⟨hfin, Ψ, hΨ⟩
  refine ⟨fun f γ m => ?_, Ψ, fun f γ m => ?_⟩
  · have h := hfin f γ m
    dsimp only at h ⊢
    convert h using 1
    ext β
    simp only [Set.mem_ofPred_eq, hP f β, hD]
    rfl
  · have h := hΨ f γ m
    dsimp only at h ⊢
    rw [h]
    apply Finset.sum_congr rfl
    intro β _
    rw [hP f β, hD]

end
