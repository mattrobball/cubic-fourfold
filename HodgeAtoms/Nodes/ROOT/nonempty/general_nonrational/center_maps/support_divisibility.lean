module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.cone_bulk_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.degreewise_component_linear
public import Mathlib.RingTheory.LaurentSeries

public section

open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open BlowupCoefficientRings

/-- A Novikov image `s` of a homogeneous element `x` of a cone-bulk completion, whose degree `w`
and whose curve degree are even, is supported on the ramified exponents: if `t` is not divisible
by `M` (with `m₀ = M`, or `M = 2 m₀` and `degA = -1`), then the `T^t` coefficient of `s` at any
curve class and bulk monomial vanishes. -/
theorem novikovImage_coeff_eq_zero_of_not_dvd
    {degA : ℤ}
    {S₀ : Type} [CommRing S₀] [Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    (lc : ℤ → S₀ →ₗ[ℂ] ℂ)
    (hlc_zero : ∀ (w k : ℤ) (y : S₀), y ∈ GS w → w ≠ k * degA → lc k y = 0)
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb} {degQ : QW →+ ℤ}
    {wt : QW →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S₀ GS QW degQ wt db)
    {MY : Type} [AddCommMonoid MY] (embY : MY →+ Amb) (energyY : MY →+ ℝ)
    {σt : Type} (hb : σt → {a : ℕ // 0 < a}) (heven : ∀ H, Even (db (hb H)))
    (m₀ : ℕ) (hm₀ : 0 < m₀) (M : ℕ)
    (hcase : m₀ = M ∨ (M = 2 * m₀ ∧ degA = -1))
    (x : degreewiseBulkCoordinateCompletion data.quotData)
    (w : ℤ) (hx : ∀ u : ℤ, u ≠ w → degreewiseCompletionComponent data.quotData x u = 0)
    (hw_even : Even w)
    (hdegQ_even : ∀ c : QW, Even (degQ c))
    (s : MvPowerSeries σt (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energyY))
    (hs : IsNovikovImage data lc m₀ embY energyY hb heven x s) :
    ∀ (J : σt →₀ ℕ) (β : MY) (t : ℤ), ¬ ((M : ℕ) : ℤ) ∣ t →
      ((MvPowerSeries.coeff J s).coeff β).coeff t = 0 := by
  intro J β t ht
  rw [hs J β t]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h.1
    have hk_div : t / (m₀ : ℤ) = k := by
      rw [hk]
      exact Int.mul_ediv_cancel_left k (by exact_mod_cast hm₀.ne')
    rcases hcase with hM | ⟨hM, hdegA⟩
    · exfalso
      apply ht
      have hMZ : (M : ℤ) = (m₀ : ℤ) := by exact_mod_cast hM.symm
      rw [hMZ]
      exact h.1
    · have hk_ne_even : ¬ Even k := by
        intro hk_even
        apply ht
        have h2 : (M : ℤ) = 2 * (m₀ : ℤ) := by exact_mod_cast hM
        rw [h2, hk]
        obtain ⟨k', hk'⟩ := even_iff_two_dvd.mp hk_even
        rw [hk']
        exact ⟨k', by ring⟩
      have hdegM_even : Even (degQ h.2.choose) := hdegQ_even _
      have hbulk_even : Even ((CountableSuperPolynomialAlgebra.monomialBidegree db
          (J.mapDomain (fun H => (⟨hb H, heven H⟩ :
            {a : {n : ℕ // 0 < n} // Even (db a)})), ∅)).1) :=
        monomialBidegree_fst_even_of_snd_empty db _
      have hw'_even : Even (w - degQ h.2.choose -
          (CountableSuperPolynomialAlgebra.monomialBidegree db
            (J.mapDomain (fun H => (⟨hb H, heven H⟩ :
              {a : {n : ℕ // 0 < n} // Even (db a)})), ∅)).1) := by
        rw [even_iff_two_dvd] at hw_even hdegM_even hbulk_even ⊢
        exact dvd_sub (dvd_sub hw_even hdegM_even) hbulk_even
      have hne : w - degQ h.2.choose -
          (CountableSuperPolynomialAlgebra.monomialBidegree db
            (J.mapDomain (fun H => (⟨hb H, heven H⟩ :
              {a : {n : ℕ // 0 < n} // Even (db a)})), ∅)).1 ≠ k * degA := by
        rw [hdegA]
        intro hkeq
        apply hk_ne_even
        have hneg : w - degQ h.2.choose -
            (CountableSuperPolynomialAlgebra.monomialBidegree db
              (J.mapDomain (fun H => (⟨hb H, heven H⟩ :
                {a : {n : ℕ // 0 < n} // Even (db a)})), ∅)).1 = -k := by
          rw [hkeq]; ring
        rw [hneg] at hw'_even
        simpa using Even.neg hw'_even
      rw [hk_div]
      exact hlc_zero _ k _ (coneBulkCoefficient_mem_of_degree data _ _ hx _ _) hne
  · rfl

end HodgeAtoms
