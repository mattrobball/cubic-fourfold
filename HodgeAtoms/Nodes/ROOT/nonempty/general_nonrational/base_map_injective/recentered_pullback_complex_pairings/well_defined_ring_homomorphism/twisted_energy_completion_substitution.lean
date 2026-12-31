module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.well_defined_ring_homomorphism.twisted_energy_completion_substitution.coefficientwise_finiteness
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.Basic.Complex.Basic
public section

namespace HodgeAtoms.ESeries

open scoped BigOperators

@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.well_defined_ring_homomorphism.twisted_energy_completion_substitution"]
theorem twisted_energy_completion_substitution
    {M K : Type*} [AddCommMonoid M] [Field K] [Algebra ℂ K]
    (energy : M →+ ℝ) (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
    (sublevel_finite : ∀ E : ℝ, Set.Finite {β : M | energy β ≤ E})
    {ι τ : Type*} [Fintype ι] [Fintype τ]
    (x₀ : ι → TauCeti.NovikovSeries K M energy)
    (F : M → MvPowerSeries τ (TauCeti.NovikovSeries K M energy))
    (F_zero : F 0 = 1)
    (F_add : ∀ β γ : M, F (β + γ) = F β * F γ) :
    let Q : M → TauCeti.NovikovSeries K M energy := fun β =>
      TauCeti.NovikovSeries.single β 1
    let c : ℂ → TauCeti.NovikovSeries K M energy :=
      algebraMap ℂ (TauCeti.NovikovSeries K M energy)
    let P : TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy → M →
          MvPowerSeries (ι ⊕ τ) (TauCeti.NovikovSeries K M energy) := fun f β =>
        ∑ m ∈ (f.coeff β).support,
          MvPowerSeries.C (c ((f.coeff β).coeff m)) *
            ∏ i, (MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i)) ^ m i
    let D : M → MvPowerSeries (ι ⊕ τ) (TauCeti.NovikovSeries K M energy) := fun β n =>
        if ∀ i : ι, n (Sum.inl i) = 0 then
          MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp n).2 (F β)
        else 0
    ((∀ (f : TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy)
          (γ : M) (n : ι ⊕ τ →₀ ℕ),
          Set.Finite {β : M |
            TauCeti.NovikovSeries.coeff
              (MvPowerSeries.coeff n (MvPowerSeries.C (Q β) * (P f β * D β))) γ ≠ 0}) ∧
    ∃ Θ : RingHom
          (TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy)
          (MvPowerSeries (ι ⊕ τ) (TauCeti.NovikovSeries K M energy)),
        ∀ (f : TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy)
          (γ : M) (n : ι ⊕ τ →₀ ℕ),
          TauCeti.NovikovSeries.coeff (MvPowerSeries.coeff n (Θ f)) γ =
            ∑ β ∈ (sublevel_finite (energy γ)).toFinset,
              TauCeti.NovikovSeries.coeff
                (MvPowerSeries.coeff n
                  (MvPowerSeries.C (Q β) * (P f β * D β))) γ)  := by
  classical
  have coeff_sum {energy : M →+ ℝ} (s : Finset M) (f : M → TauCeti.NovikovSeries K M energy)
      (γ : M) : (∑ i ∈ s, f i).coeff γ = ∑ i ∈ s, (f i).coeff γ := by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
      rfl
  have coeff_sum_ps {energy : M →+ ℝ} (s : Finset (((ι ⊕ τ) →₀ ℕ) × ((ι ⊕ τ) →₀ ℕ))) (f : (((ι ⊕ τ) →₀ ℕ) × ((ι ⊕ τ) →₀ ℕ)) → TauCeti.NovikovSeries K M energy)
      (γ : M) : (∑ i ∈ s, f i).coeff γ = ∑ i ∈ s, (f i).coeff γ := by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
      rfl
  have energy_le_of_add_eq (energy : M →+ ℝ) (positive : ∀ β : M, β ≠ 0 → 0 < energy β) {α β δ : M} (h : α + β = δ) :
      energy α ≤ energy δ := by
    have hβ : 0 ≤ energy β := by
      by_cases h0 : β = 0
      · simp [h0]
      · exact le_of_lt (positive β h0)
    rw [← h, map_add]
    linarith
  have coeff_mul_eq_sum_poly (energy : M →+ ℝ) (positive : ∀ β : M, β ≠ 0 → 0 < energy β) (a b : TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy) (δ : M) (S : Finset M)
      (hS : ∀ β, energy β ≤ energy δ → β ∈ S) :
      (a * b).coeff δ =
        ∑ p ∈ S ×ˢ S, if p.1 + p.2 = δ then a.coeff p.1 * b.coeff p.2 else 0 := by
    rw [TauCeti.NovikovSeries.coeff_mul_eq_sum
      (s := (S ×ˢ S).filter fun p => p.1 + p.2 = δ)
      (fun p hp => (Finset.mem_filter.mp hp).2) (fun u v huv hu hv => ?_), Finset.sum_filter]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hS u (energy_le_of_add_eq energy positive huv),
        hS v (energy_le_of_add_eq energy positive ((add_comm v u).trans huv))⟩, huv⟩
  have coeff_mul_eq_sum (energy : M →+ ℝ) (positive : ∀ β : M, β ≠ 0 → 0 < energy β) (a b : TauCeti.NovikovSeries K M energy) (δ : M) (S : Finset M)
      (hS : ∀ β, energy β ≤ energy δ → β ∈ S) :
      (a * b).coeff δ =
        ∑ p ∈ S ×ˢ S, if p.1 + p.2 = δ then a.coeff p.1 * b.coeff p.2 else 0 := by
    rw [TauCeti.NovikovSeries.coeff_mul_eq_sum
      (s := (S ×ˢ S).filter fun p => p.1 + p.2 = δ)
      (fun p hp => (Finset.mem_filter.mp hp).2) (fun u v huv hu hv => ?_), Finset.sum_filter]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hS u (energy_le_of_add_eq energy positive huv),
        hS v (energy_le_of_add_eq energy positive ((add_comm v u).trans huv))⟩, huv⟩
  have coeff_mul_congr (energy : M →+ ℝ) (positive : ∀ β : M, β ≠ 0 → 0 < energy β) (sublevel_finite : ∀ E : ℝ, Set.Finite {β : M | energy β ≤ E})
      {a a' b b' : TauCeti.NovikovSeries K M energy} {E : ℝ}
      (ha : ∀ β, energy β ≤ E → a.coeff β = a'.coeff β)
      (hb : ∀ β, energy β ≤ E → b.coeff β = b'.coeff β)
      {δ : M} (hδ : energy δ ≤ E) : (a * b).coeff δ = (a' * b').coeff δ := by
    classical
    have hS : ∀ β, energy β ≤ energy δ → β ∈ (sublevel_finite (energy δ)).toFinset :=
      fun β h => (sublevel_finite _).mem_toFinset.mpr h
    rw [coeff_mul_eq_sum energy positive a b δ _ hS, coeff_mul_eq_sum energy positive a' b' δ _ hS]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hsum : p.1 + p.2 = δ
    · have h1 := energy_le_of_add_eq energy positive hsum
      have h2 := energy_le_of_add_eq energy positive ((add_comm p.2 p.1).trans hsum)
      simp only [hsum, ↓reduceIte, ha _ (h1.trans hδ), hb _ (h2.trans hδ)]
    · simp only [hsum, ↓reduceIte]
  have coeff_mul_eq_zero_of_left (energy : M →+ ℝ) (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
      (sublevel_finite : ∀ E : ℝ, Set.Finite {β : M | energy β ≤ E})
      {a : TauCeti.NovikovSeries K M energy} (b : TauCeti.NovikovSeries K M energy) {δ : M}
      (ha : ∀ β, energy β ≤ energy δ → a.coeff β = 0) : (a * b).coeff δ = 0 := by
    rw [coeff_mul_congr energy positive sublevel_finite (a' := 0) (b' := b) ha
      (fun _ _ => rfl) le_rfl, zero_mul]
    rfl
  have coeff_mul_single (energy : M →+ ℝ) (positive : ∀ β : M, β ≠ 0 → 0 < energy β) (sublevel_finite : ∀ E : ℝ, Set.Finite {β : M | energy β ≤ E})
      {a b : TauCeti.NovikovSeries K M energy} {β β' : M} {u u' : K}
      (ha : ∀ γ, a.coeff γ = if γ = β then u else 0)
      (hb : ∀ γ, b.coeff γ = if γ = β' then u' else 0) (δ : M) :
      (a * b).coeff δ = if δ = β + β' then u * u' else 0 := by
    classical
    have hS : ∀ γ, energy γ ≤ energy δ → γ ∈ (sublevel_finite (energy δ)).toFinset :=
      fun γ h => (sublevel_finite _).mem_toFinset.mpr h
    rw [coeff_mul_eq_sum energy positive a b δ _ hS]
    by_cases hδ : δ = β + β'
    · rw [Finset.sum_eq_single (β, β')]
      · simp [ha, hb, hδ]
      · intro p _ hp
        by_cases h1 : p.1 = β
        · have h2 : p.2 ≠ β' := fun h2 => hp (Prod.ext h1 h2)
          simp [hb, h2]
        · simp [ha, h1]
      · intro hmem
        exfalso
        apply hmem
        exact Finset.mem_product.mpr
          ⟨hS _ (energy_le_of_add_eq energy positive hδ.symm),
            hS _ (energy_le_of_add_eq energy positive ((add_comm β' β).trans hδ.symm))⟩
    · simp only [hδ, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro p _
      by_cases hsum : p.1 + p.2 = δ
      · by_cases h1 : p.1 = β
        · by_cases h2 : p.2 = β'
          · exact absurd (by rw [← hsum, h1, h2]) hδ
          · simp [hb, h2]
        · simp [ha, h1]
      · simp [hsum]
  have powerSeries_coeff_mul_congr (energy : M →+ ℝ) (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
      (sublevel_finite : ∀ E : ℝ, Set.Finite {β : M | energy β ≤ E})
      {X X' Y Y' : MvPowerSeries (ι ⊕ τ) (TauCeti.NovikovSeries K M energy)} {E : ℝ}
      (hX : ∀ n γ, energy γ ≤ E →
        (MvPowerSeries.coeff n X).coeff γ = (MvPowerSeries.coeff n X').coeff γ)
      (hY : ∀ n γ, energy γ ≤ E →
        (MvPowerSeries.coeff n Y).coeff γ = (MvPowerSeries.coeff n Y').coeff γ)
      (n : (ι ⊕ τ) →₀ ℕ) {γ : M} (hγ : energy γ ≤ E) :
      (MvPowerSeries.coeff n (X * Y)).coeff γ = (MvPowerSeries.coeff n (X' * Y')).coeff γ := by
    classical
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, coeff_sum_ps, coeff_sum_ps]
    apply Finset.sum_congr rfl
    intro p _
    exact coeff_mul_congr energy positive sublevel_finite (fun β hβ => hX p.1 β hβ)
      (fun β hβ => hY p.2 β hβ) hγ
  classical
  intro Q c P D
  constructor
  · intro f γ n
    exact HodgeAtoms.ESeries.coefficientwise_finiteness energy positive sublevel_finite
      (fun β => f.coeff β) (fun E => (f.finite_le E).subset fun _ h => ⟨h.2, h.1⟩) x₀ F γ n
  have hS : ∀ E β, energy β ≤ E → β ∈ (sublevel_finite E).toFinset :=
    fun E β h => (sublevel_finite E).mem_toFinset.mpr h
  have henergy0 : ∀ γ : M, energy 0 ≤ energy γ := fun γ =>
    energy_le_of_add_eq energy positive (zero_add γ)
  let cH : ℂ →+* TauCeti.NovikovSeries K M energy :=
    algebraMap ℂ (TauCeti.NovikovSeries K M energy)
  have hQ0 : Q 0 = 1 := TauCeti.NovikovSeries.single_zero_one
  have hQadd : ∀ β γ : M, Q (β + γ) = Q β * Q γ := by
    intro β γ
    simp [Q]
  -- `D β` is `F β` with its variables renamed into the `η_d` block
  have hD : ∀ β, D β = MvPowerSeries.rename (Function.Embedding.inr : τ ↪ ι ⊕ τ) (F β) := by
    intro β
    ext n : 1
    by_cases hn : ∀ i, n (Sum.inl i) = 0
    · have hn' : n = Finsupp.embDomain (Function.Embedding.inr : τ ↪ ι ⊕ τ)
          (Finsupp.sumFinsuppEquivProdFinsupp n).2 := by
        ext j
        cases j with
        | inl i => simp [hn i]
        | inr t =>
          rw [show (Sum.inr t : ι ⊕ τ) = (Function.Embedding.inr : τ ↪ ι ⊕ τ) t from rfl,
            Finsupp.embDomain_apply_self, Finsupp.snd_sumFinsuppEquivProdFinsupp]
          rfl
      calc MvPowerSeries.coeff n (D β)
          = MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp n).2 (F β) := by
            change (if _ then _ else _) = _
            simp only [hn, implies_true, ↓reduceIte]
        _ = MvPowerSeries.coeff (Finsupp.embDomain (Function.Embedding.inr : τ ↪ ι ⊕ τ)
              (Finsupp.sumFinsuppEquivProdFinsupp n).2)
              (MvPowerSeries.rename (Function.Embedding.inr : τ ↪ ι ⊕ τ) (F β)) :=
            (MvPowerSeries.coeff_embDomain_rename _ _ _).symm
        _ = _ := by rw [← hn']
    · rw [MvPowerSeries.coeff_rename_eq_zero]
      · change (if _ then _ else _) = _
        simp only [hn, ↓reduceIte]
      · rintro ⟨x, hx⟩
        apply hn
        intro i
        rw [← hx]
        exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨t, ht⟩; cases ht)
  have hD0 : D 0 = 1 := by rw [hD, F_zero, map_one]
  have hDadd : ∀ β γ : M, D (β + γ) = D β * D γ := by
    intro β γ
    rw [hD, hD, hD, F_add, map_mul]
  -- the multiplicative character `β ↦ Q^β F(β)` and the polynomial evaluation
  let ψ : Multiplicative M →* MvPowerSeries (ι ⊕ τ) (TauCeti.NovikovSeries K M energy) :=
    { toFun := fun m => MvPowerSeries.C (Q m.toAdd) * D m.toAdd
      map_one' := by
        change MvPowerSeries.C (Q 0) * D 0 = 1
        rw [hQ0, hD0, map_one, one_mul]
      map_mul' := by
        intro x y
        change MvPowerSeries.C (Q (x.toAdd + y.toAdd)) * D (x.toAdd + y.toAdd) =
          MvPowerSeries.C (Q x.toAdd) * D x.toAdd * (MvPowerSeries.C (Q y.toAdd) * D y.toAdd)
        rw [hQadd, hDadd, map_mul]
        ring }
  let φ : MvPolynomial ι ℂ →+* MvPowerSeries (ι ⊕ τ) (TauCeti.NovikovSeries K M energy) :=
    MvPolynomial.eval₂Hom ((MvPowerSeries.C (σ := ι ⊕ τ)).comp cH)
      (fun i => MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i))
  have hP : ∀ f β, P f β = φ (f.coeff β) := by
    intro f β
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
    rfl
  let L := AddMonoidAlgebra.liftNCRingHom φ ψ (fun _ _ => Commute.all _ _)
  -- finite truncations below an energy bound
  let cut : TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy → ℝ →
      AddMonoidAlgebra (MvPolynomial ι ℂ) M := fun f E =>
    AddMonoidAlgebra.ofCoeff (Finsupp.onFinset (sublevel_finite E).toFinset
      (fun β => if energy β ≤ E then f.coeff β else 0) (fun β hβ => hS E β (by
        by_contra h
        simp [h] at hβ)))
  have hcut_coeff : ∀ f E β, energy β ≤ E → (cut f E).coeff β = f.coeff β := by
    intro f E β h
    simp [cut, h]
  have hcut_supp : ∀ f E, (cut f E).coeff.support ⊆ (sublevel_finite E).toFinset :=
    by
    intro f E β hβ
    apply hS
    by_contra h
    apply Finsupp.mem_support_iff.mp hβ
    simp [cut, h]
  have hLsum : ∀ f E, L (cut f E) =
      ∑ β ∈ (sublevel_finite E).toFinset, MvPowerSeries.C (Q β) * (P f β * D β) := by
    intro f E
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single (cut f E)]
    rw [map_finsuppSum, Finsupp.sum_of_support_subset _ (hcut_supp f E) _ (by
      intro β _
      simp)]
    apply Finset.sum_congr rfl
    intro β hβ
    rw [AddMonoidAlgebra.liftNCRingHom_single,
      hcut_coeff f E β ((sublevel_finite E).mem_toFinset.mp hβ), hP]
    change φ _ * (MvPowerSeries.C (Q β) * D β) = _
    ring
  have hLvan : ∀ (x : AddMonoidAlgebra (MvPolynomial ι ℂ) M) (e : ℝ),
      (∀ β, energy β ≤ e → x.coeff β = 0) → ∀ n γ, energy γ ≤ e →
        (MvPowerSeries.coeff n (L x)).coeff γ = 0 := by
    intro x e hx n γ hγ
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single x]
    rw [map_finsuppSum, Finsupp.sum, map_sum, coeff_sum]
    apply Finset.sum_eq_zero
    intro β hβ
    rw [AddMonoidAlgebra.liftNCRingHom_single]
    change (MvPowerSeries.coeff n (φ _ * (MvPowerSeries.C (Q β) * D β))).coeff γ = 0
    rw [show φ (x.coeff β) * (MvPowerSeries.C (Q β) * D β) =
      MvPowerSeries.C (Q β) * (φ (x.coeff β) * D β) by ring, MvPowerSeries.coeff_C_mul]
    apply coeff_mul_eq_zero_of_left energy positive sublevel_finite
    intro δ hδ
    have hβe : ¬ energy β ≤ e := fun h => (Finsupp.mem_support_iff.mp hβ) (hx β h)
    change (TauCeti.NovikovSeries.single β (1 : K)).coeff δ = 0
    have hne : δ ≠ β := by
      rintro rfl
      exact hβe (hδ.trans hγ)
    simp [hne]
  have hcutmul : ∀ f g E β, energy β ≤ E → (cut f E * cut g E).coeff β = (f * g).coeff β := by
    intro f g E β hβ
    have hS' : ∀ γ, energy γ ≤ energy β → γ ∈ (sublevel_finite E).toFinset :=
      fun γ h => hS E γ (h.trans hβ)
    rw [coeff_mul_eq_sum_poly energy positive f g β _ hS', AddMonoidAlgebra.coeff_mul,
      Finsupp.sum_of_support_subset _ (hcut_supp f E) _ (by
        intro x _
        simp [Finsupp.sum]), Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finsupp.sum_of_support_subset _ (hcut_supp g E) _ (by
      intro y _
      simp)]
    apply Finset.sum_congr rfl
    intro y hy
    rw [hcut_coeff f E x ((sublevel_finite E).mem_toFinset.mp hx),
      hcut_coeff g E y ((sublevel_finite E).mem_toFinset.mp hy)]
  -- the substitution, defined coefficientwise from the truncations
  let Θc : TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy →
      MvPowerSeries (ι ⊕ τ) (TauCeti.NovikovSeries K M energy) := fun f n =>
    ⟨fun γ => (MvPowerSeries.coeff n (L (cut f (energy γ)))).coeff γ,
      fun E => (sublevel_finite E).subset fun γ hγ => hγ.2.le⟩
  have hΘc : ∀ f n γ, (MvPowerSeries.coeff n (Θc f)).coeff γ =
      (MvPowerSeries.coeff n (L (cut f (energy γ)))).coeff γ := fun _ _ _ => rfl
  have hstab : ∀ f E n γ, energy γ ≤ E →
      (MvPowerSeries.coeff n (L (cut f E))).coeff γ = (MvPowerSeries.coeff n (Θc f)).coeff γ := by
    intro f E n γ hγ
    rw [hΘc]
    have hsplit : L (cut f E) = L (cut f (energy γ)) + L (cut f E - cut f (energy γ)) := by
      rw [← map_add, add_sub_cancel]
    rw [hsplit, map_add]
    change (MvPowerSeries.coeff n (L (cut f (energy γ)))).coeff γ +
      (MvPowerSeries.coeff n (L (cut f E - cut f (energy γ)))).coeff γ = _
    rw [hLvan (cut f E - cut f (energy γ)) (energy γ) _ n γ le_rfl, add_zero]
    intro β hβ
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hcut_coeff _ _ _ (hβ.trans hγ),
      hcut_coeff _ _ _ hβ, sub_self]
  refine ⟨{ toFun := Θc, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · ext n : 1
    apply TauCeti.NovikovSeries.ext
    intro γ
    rw [hΘc, hLsum, Finset.sum_eq_single 0]
    · rw [hP, hQ0, hD0]
      have h1 : (1 : TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy).coeff 0 = 1 := by
        simp
      rw [h1, map_one, map_one, one_mul, one_mul]
    · intro β _ hβ
      have h0 : (1 : TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy).coeff β = 0 := by
        simp [TauCeti.NovikovSeries.coeff_one, hβ]
      rw [hP, h0, map_zero, zero_mul, mul_zero]
    · intro h
      exact absurd (hS _ 0 (henergy0 γ)) h
  · intro f g
    ext n : 1
    apply TauCeti.NovikovSeries.ext
    intro γ
    change (MvPowerSeries.coeff n (Θc (f * g))).coeff γ =
      (MvPowerSeries.coeff n (Θc f * Θc g)).coeff γ
    rw [hΘc]
    have h1 : (MvPowerSeries.coeff n (L (cut (f * g) (energy γ)))).coeff γ =
        (MvPowerSeries.coeff n (L (cut f (energy γ) * cut g (energy γ)))).coeff γ := by
      have hsplit : L (cut (f * g) (energy γ)) = L (cut f (energy γ) * cut g (energy γ)) +
          L (cut (f * g) (energy γ) - cut f (energy γ) * cut g (energy γ)) := by
        rw [← map_add, add_sub_cancel]
      rw [hsplit, map_add]
      change _ + (MvPowerSeries.coeff n
        (L (cut (f * g) (energy γ) - cut f (energy γ) * cut g (energy γ)))).coeff γ = _
      rw [hLvan (cut (f * g) (energy γ) - cut f (energy γ) * cut g (energy γ)) (energy γ) _ n γ
        le_rfl, add_zero]
      intro β hβ
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hcut_coeff _ _ _ hβ,
        hcutmul f g _ β hβ, sub_self]
    rw [h1, map_mul]
    exact powerSeries_coeff_mul_congr energy positive sublevel_finite
      (fun n' γ' hγ' => hstab f _ n' γ' hγ') (fun n' γ' hγ' => hstab g _ n' γ' hγ') n le_rfl
  · ext n : 1
    apply TauCeti.NovikovSeries.ext
    intro γ
    rw [hΘc, hLsum]
    rw [Finset.sum_eq_zero]
    intro β _
    have h0 : (0 : TauCeti.NovikovSeries (MvPolynomial ι ℂ) M energy).coeff β = 0 := rfl
    rw [hP, h0, map_zero, zero_mul, mul_zero]
  · intro f g
    ext n : 1
    apply TauCeti.NovikovSeries.ext
    intro γ
    change (MvPowerSeries.coeff n (Θc (f + g))).coeff γ =
      (MvPowerSeries.coeff n (Θc f + Θc g)).coeff γ
    rw [map_add]
    change _ = (MvPowerSeries.coeff n (Θc f)).coeff γ + (MvPowerSeries.coeff n (Θc g)).coeff γ
    rw [hΘc, hΘc, hΘc, hLsum, hLsum, hLsum]
    have hPadd : ∀ β, P (f + g) β = P f β + P g β := by
      intro β
      rw [hP, hP, hP, show (f + g).coeff β = f.coeff β + g.coeff β from rfl, map_add]
    simp only [hPadd, add_mul, mul_add, Finset.sum_add_distrib, map_add]
    rfl
  · intro f γ n
    change (MvPowerSeries.coeff n (Θc f)).coeff γ = _
    rw [hΘc, hLsum, map_sum, coeff_sum]

end HodgeAtoms.ESeries
