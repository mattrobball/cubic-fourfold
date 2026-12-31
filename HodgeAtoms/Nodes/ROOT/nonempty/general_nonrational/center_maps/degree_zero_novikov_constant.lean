module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.cone_bulk_degree

public section

open scoped DirectSum TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

section

private theorem degreeZeroNovikovConstant_aux
    {degA : ℤ} (hdegA : degA < 0)
    {S₀ : Type} [AddCommGroup S₀] [Module ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    (lc : ℤ → S₀ →ₗ[ℂ] ℂ)
    (hlc_zero : ∀ (w k : ℤ) (y : S₀), y ∈ GS w → w ≠ k * degA → lc k y = 0)
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb}
    {db : {a : ℕ // 0 < a} → ℕ}
    {MY : Type} [AddCommMonoid MY] (embY : MY →+ Amb) (energyY : MY →+ ℝ)
    {σt : Type} (hb : σt → {a : ℕ // 0 < a}) (heven : ∀ H, Even (db (hb H)))
    (m₀ : ℕ) (hm₀ : 0 < m₀)
    (F : QW → (({a : {n : ℕ // 0 < n} // Even (db a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (db a)}) → S₀)
    (hF : F 0 (0, ∅) ∈ GS 0)
    (s : MvPowerSeries σt (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energyY))
    (hs : open Classical in
      ∀ (I : σt →₀ ℕ) (β : MY) (n : ℤ),
        ((MvPowerSeries.coeff I s).coeff β).coeff n =
          if h : (m₀ : ℤ) ∣ n ∧ ∃ c : QW, (c : Amb) = embY β then
            lc (n / m₀) (F h.2.choose
              (I.mapDomain (fun H => (⟨hb H, heven H⟩ : {a : {n : ℕ // 0 < n} // Even (db a)})),
                ∅))
          else 0) :
    (MvPowerSeries.coeff (0 : σt →₀ ℕ) s).coeff 0 =
      algebraMap ℂ (LaurentSeries ℂ) (((MvPowerSeries.coeff (0 : σt →₀ ℕ) s).coeff 0).coeff 0) := by
  have halg : ∀ c : ℂ, algebraMap ℂ (LaurentSeries ℂ) c = HahnSeries.C c := fun c => by
    change HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c) = HahnSeries.C c
    exact HahnSeries.ofPowerSeries_C c
  rw [halg]
  ext m
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte]
  · simp only [hm, ↓reduceIte]
    rw [hs 0 0 m]
    open Classical in
    by_cases h : (m₀ : ℤ) ∣ m ∧ ∃ c : QW, (c : Amb) = embY 0
    · rw [dif_pos h]
      have hq0 : h.2.choose = 0 := Subtype.ext (h.2.choose_spec.trans (map_zero embY))
      have hdiv_ne : m / (m₀ : ℤ) ≠ 0 := by
        intro hz
        obtain ⟨q, hq⟩ := h.1
        have hm0_ne : (m₀ : ℤ) ≠ 0 := by exact_mod_cast hm₀.ne'
        have hq0' : q = 0 := by
          have := Int.mul_ediv_cancel_left q hm0_ne
          rw [← hq, hz] at this
          exact this.symm
        exact hm (by rw [hq, hq0', mul_zero])
      have hne_mul : (0 : ℤ) ≠ (m / (m₀ : ℤ)) * degA := by
        intro heq
        have h0 : (m / (m₀ : ℤ)) * degA = 0 := heq.symm
        rcases mul_eq_zero.mp h0 with h1 | h2
        · exact hdiv_ne h1
        · omega
      have hmb0 :
          ((0 : σt →₀ ℕ).mapDomain (fun H => (⟨hb H, heven H⟩ : {a : {n : ℕ // 0 < n} // Even (db a)})),
            (∅ : Finset {a : {n : ℕ // 0 < n} // Odd (db a)})) = (0, ∅) :=
        Prod.ext (Finsupp.mapDomain_zero (f := fun H =>
          (⟨hb H, heven H⟩ : {a : {n : ℕ // 0 < n} // Even (db a)}))) rfl
      rw [hq0, hmb0]
      exact hlc_zero 0 (m / (m₀ : ℤ)) (F 0 (0, ∅)) hF hne_mul
    · rw [dif_neg h]

/-- On a `ℤ`-graded commutative `ℂ`-algebra `(S₀, GS)` with `ℂ`-linear functionals
`lc : ℤ → S₀ →ₗ[ℂ] ℂ` vanishing on `GS w` whenever `w ≠ k * degA` (for a negative integer `degA`),
(1) for every `w : ℤ` and `y ∈ GS w`, `lc k y = 0` for all sufficiently negative `k`, and
(2) any Novikov image (with `m₀ > 0`) of a degree-`0` element of a cone-bulk completion over
`(S₀, GS)` has its `(Q = 0, t̃ = 0)` constant term in `ℂ ⊆ LaurentSeries ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.center_maps.degree_zero_novikov_constant"]
theorem degreeZeroNovikovConstant
    {degA : ℤ} (hdegA : degA < 0)
    {S₀ : Type} [CommRing S₀] [Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    (lc : ℤ → S₀ →ₗ[ℂ] ℂ)
    (hlc_zero : ∀ (w k : ℤ) (y : S₀), y ∈ GS w → w ≠ k * degA → lc k y = 0)
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb} {degQ : QW →+ ℤ}
    {wt : QW →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S₀ GS QW degQ wt db) :
    (∀ (w : ℤ) (y : S₀), y ∈ GS w → ∃ k₀ : ℤ, ∀ k < k₀, lc k y = 0) ∧
    (∀ {MY : Type} [AddCommMonoid MY] (embY : MY →+ Amb) (energyY : MY →+ ℝ)
        {σt : Type} (hb : σt → {a : ℕ // 0 < a}) (heven : ∀ H, Even (db (hb H)))
        (m₀ : ℕ) (_hm₀ : 0 < m₀)
        (x : degreewiseBulkCoordinateCompletion data.quotData)
        (s : MvPowerSeries σt (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energyY)),
      (∀ u : ℤ, u ≠ 0 → degreewiseCompletionComponent data.quotData x u = 0) →
      IsNovikovImage data lc m₀ embY energyY hb heven x s →
      (MvPowerSeries.coeff (0 : σt →₀ ℕ) s).coeff 0 =
        algebraMap ℂ (LaurentSeries ℂ) (((MvPowerSeries.coeff (0 : σt →₀ ℕ) s).coeff 0).coeff 0)) :=
  ⟨fun w y hy =>
    ⟨-|w| - 1, fun k hk => hlc_zero w k y hy (by
      have hw_nn : 0 ≤ |w| := abs_nonneg w
      have hw_le : w ≤ |w| := le_abs_self w
      have h1 : degA ≤ -1 := by omega
      have h2 : 0 ≤ -k := by omega
      have h3 : (-k) * degA ≤ (-k) * (-1) := Int.mul_le_mul_of_nonneg_left h1 h2
      have h4 : -k ≤ k * degA := by linarith
      omega)⟩,
   by
     intro MY' _ embY' energyY' σt' hb' heven' m₀' hm₀' x' s' hcomp' hs'
     exact degreeZeroNovikovConstant_aux hdegA lc hlc_zero embY' energyY' hb' heven' m₀' hm₀'
       (fun c mb => coneBulkCoefficient data c mb x')
       (by
         have hmb : (CountableSuperPolynomialAlgebra.monomialBidegree db (0, ∅)).1 = 0 := by
           simp [CountableSuperPolynomialAlgebra.monomialBidegree]
         simpa [hmb] using coneBulkCoefficient_mem_of_degree data 0 x' hcomp' 0 (0, ∅))
       s' hs'⟩

end

end HodgeAtoms
