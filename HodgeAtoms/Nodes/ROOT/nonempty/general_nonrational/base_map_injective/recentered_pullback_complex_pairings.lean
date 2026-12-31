module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.divisor_character.formal_exp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.least_energy_injectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.well_defined_ring_homomorphism.exponential_weight_character.positive_energy_formal_exponential_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.least_energy_injectivity.shifted_series_coeff_zero
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.EuclideanDomain.Field

public section

open MvPowerSeries

/-- Let `(M, +, 0)` be a commutative additive monoid and let `energy : M →+ ℝ` be additive,
with `energy 0 = 0`, `energy β > 0` for `β ≠ 0`, and `{β : M | energy β ≤ E}` finite for every
real `E`. Let `K` be a field containing `ℂ`. Write `B = TauCeti.NovikovSeries K M energy` for
the energy-completed monoid algebra `K[[M]]` with its Cauchy product, and write `C_M` for the
ring `TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy` of energy-finite sums
`∑_β Q^β p_β(x)` with `p_β ∈ ℂ[x]` in a finite tuple of variables indexed by `ι`.

Fix a finite tuple of divisor coordinates indexed by `Fin n`, series
`x₀ : ι → B` and `d₀ : Fin n → B`, and complex scalars `a : Fin n → ℂ` with
`(d₀ i).coeff 0 = algebraMap ℂ K (a i)` for every `i`. There is no restriction forcing
`(x₀ j).coeff 0` to lie in `ℂ`; those constant terms are arbitrary elements of `K`.
Fix additive maps `c i : M →+ ℂ`.

For independent formal variables `η_x` (indexed by `ι`) and `η_d` (indexed by `Fin n`),
define `Ψ : C_M → B[[η_x, η_d]]` by
`Ψ (∑_β Q^β p_β(x)) = ∑_β Q^β p_β(x₀(Q) + η_x) · exp (∑_i (d₀ i(Q) + η_{d,i}) (c i β))`.
The exponential is the ordinary complex exponential of `∑_i a i * (c i β)`, multiplied by
the energy-filtered formal exponential of
`∑_i ((d₀ i - algebraMap ℂ B (a i)) + η_{d,i}) (c i β)`.
That formal-exponential argument lies in the ideal of positive Novikov energy and the `η_d`
variables: its joint zero-energy, zero-variable coefficient vanishes. Only finitely many
classes `β` with `energy β ≤ energy γ` contribute to the `Q^γ` coefficient.

Then `Ψ` is a well-defined injective ring homomorphism `C_M → B[[η_x, η_d]]`.
-/
@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings"]
theorem recentered_pullback_complex_pairings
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
      ∑ j ∈ (f.coeff β).support,
        MvPowerSeries.C (coeffMap ((f.coeff β).coeff j)) *
          ∏ i, (MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i)) ^ j i
    let D : M → MvPowerSeries (ι ⊕ Fin n) B := fun β m =>
      if ∀ i : ι, m (Sum.inl i) = 0 then
        MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp m).2 (F β)
      else 0
    ((∀ β : M, (MvPowerSeries.coeff (0 : Fin n →₀ ℕ) (u β)).coeff (0 : M) = 0) ∧
      (∀ (f : TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy)
        (γ : M) (m : (ι ⊕ Fin n) →₀ ℕ),
      {β : M | TauCeti.NovikovSeries.coeff
        (MvPowerSeries.coeff m (MvPowerSeries.C (Q β) * (P f β * D β))) γ ≠ 0}.Finite) ∧
      ∃ Ψ : RingHom
          (TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy)
          (MvPowerSeries (ι ⊕ Fin n) B),
        Function.Injective Ψ ∧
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
  have halg (z : ℂ) : algebraMap ℂ B z = algebraMap K B (algebraMap ℂ K z) := by
    simp [B, TauCeti.NovikovSeries.algebraMap_apply]
  let q : Fin n → B := fun i => d₀ i - algebraMap ℂ B (a i)
  have h_vanish : ∀ β : M,
      (MvPowerSeries.coeff (0 : Fin n →₀ ℕ) (u β)).coeff (0 : M) = 0 := by
    apply (positive_energy_formal_exponential_character energy positive c q ?_).1
    intro i
    simpa only [q, halg] using
      shifted_series_coeff_zero energy a d₀ constant_terms i
  have h_wd :=
    well_defined_ring_homomorphism energy positive finite_energy_sublevels n x₀ d₀ a
      constant_terms c
  have hP : ∀ (f : TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy) (β : M),
      MvPolynomial.eval₂ ((MvPowerSeries.C (σ := ι ⊕ Fin n)).comp
        (algebraMap ℂ (TauCeti.NovikovSeries K M energy)))
        (fun i => MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i))
        (f.coeff β) =
      ∑ j ∈ (f.coeff β).support,
        MvPowerSeries.C (algebraMap ℂ (TauCeti.NovikovSeries K M energy) ((f.coeff β).coeff j)) *
          ∏ i, (MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i)) ^ j i := by
    intro f β
    rw [MvPolynomial.eval₂_eq']
    rfl
  have hD : ∀ (G : MvPowerSeries (Fin n) (TauCeti.NovikovSeries K M energy)),
      MvPowerSeries.rename Sum.inr G =
      (fun m : (ι ⊕ Fin n) →₀ ℕ =>
        if ∀ i : ι, m (Sum.inl i) = 0 then
          MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp m).2 G
        else 0) := by
    classical
    intro G
    symm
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
  have h_le :=
    least_energy_injectivity energy positive finite_energy_sublevels n x₀ a c d₀ constant_terms
  let Ψ : RingHom
      (TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy)
      (MvPowerSeries (ι ⊕ Fin n) B) := Classical.choose h_wd.2
  have hΨ := Classical.choose_spec h_wd.2
  have hinj : Function.Injective Ψ := h_le
  refine ⟨h_vanish, fun f γ m => ?_, Ψ, hinj, fun f γ m => ?_⟩
  · have h := h_wd.1 f γ m
    dsimp only at h ⊢
    convert h using 1
    ext β
    simp only [Set.mem_ofPred_eq, hP f β, hD]
  · have h := hΨ f γ m
    dsimp only at h ⊢
    rw [h]
    apply Finset.sum_congr rfl
    intro β _
    rw [hP f β, hD]

end
