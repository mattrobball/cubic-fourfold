module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image_exists.cone_bulk_finite_support

public section

namespace HodgeAtoms

open BlowupCoefficientRings

attribute [local irreducible] coneBulkCoefficient

private theorem isNovikovImage_exists_aux
    {S₀ : Type} [Zero S₀]
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb} {wt : QW →+ ℝ}
    {MY : Type} [AddCommMonoid MY] (ι : MY →+ Amb) (hι : Function.Injective ι)
    (energy : MY →+ ℝ)
    (hcompat : ∀ E : ℝ, ∃ C : ℝ, ∀ (β : MY) (c : QW), (c : Amb) = ι β → energy β < E →
      wt c ≤ C)
    {σ : Type} (cb : (σ →₀ ℕ) → QW → S₀)
    (lc : ℤ → S₀ → ℂ) (m₀ : ℕ)
    (hlc_zero : ∀ k, lc k 0 = 0)
    (hlc_all : ∀ y : S₀, ∃ k₀ : ℤ, ∀ k < k₀, lc k y = 0)
    (hfin_cb : ∀ (I : σ →₀ ℕ) (C : ℝ), {c : QW | cb I c ≠ 0 ∧ wt c ≤ C}.Finite) :
    ∃ s : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy),
      open Classical in
      ∀ (I : σ →₀ ℕ) (β : MY) (n : ℤ),
        ((MvPowerSeries.coeff I s).coeff β).coeff n =
          if h : (m₀ : ℤ) ∣ n ∧ ∃ c : QW, (c : Amb) = ι β then
            lc (n / m₀) (cb I h.2.choose)
          else 0 := by
  open Classical in
  let rawCoeff (I : σ →₀ ℕ) (β : MY) (n : ℤ) : ℂ :=
    if h : (m₀ : ℤ) ∣ n ∧ ∃ c : QW, (c : Amb) = ι β then
      lc (n / m₀) (cb I h.2.choose)
    else 0
  have h_pwo : ∀ (I : σ →₀ ℕ) (β : MY), (Function.support (rawCoeff I β)).IsPWO := by
    intro I β
    have hbdd : ∃ n₀ : ℤ, ∀ n < n₀, rawCoeff I β n = 0 := by
      by_cases hβ : ∃ c : QW, (c : Amb) = ι β
      · by_cases hm₀ : m₀ = 0
        · refine ⟨0, fun n hn => ?_⟩
          simp only [rawCoeff, hm₀, Nat.cast_zero, zero_dvd_iff]
          split_ifs with h
          · omega
          · rfl
        · obtain ⟨k₀, hk₀⟩ := hlc_all (cb I hβ.choose)
          refine ⟨(m₀ : ℤ) * k₀, fun n hn => ?_⟩
          simp only [rawCoeff]
          split_ifs with h
          · have hpos : (0 : ℤ) < (m₀ : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hm₀)
            have hmul : (m₀ : ℤ) * (n / (m₀ : ℤ)) = n := Int.mul_ediv_cancel' h.1
            have hlt : n / (m₀ : ℤ) < k₀ := by
              by_contra hge
              have h1 : (m₀ : ℤ) * k₀ ≤ (m₀ : ℤ) * (n / (m₀ : ℤ)) :=
                Int.mul_le_mul_of_nonneg_left (not_lt.mp hge) (le_of_lt hpos)
              omega
            exact hk₀ (n / (m₀ : ℤ)) hlt
          · rfl
      · refine ⟨0, fun n _ => ?_⟩
        simp only [rawCoeff, hβ, and_false, ↓reduceDIte]
    rcases hbdd with ⟨n₀, hn₀⟩
    have hsub : Function.support (rawCoeff I β) ⊆ Set.Ici n₀ := by
      intro n hn
      simp only [Set.mem_Ici]
      by_contra hlt
      exact hn (hn₀ n (not_le.mp hlt))
    have hwf : (Set.Ici n₀).IsWF := BddBelow.wellFoundedOn_lt ⟨n₀, fun _ h => h⟩
    exact hwf.isPWO.mono hsub
  let mkLaurent (I : σ →₀ ℕ) (β : MY) : LaurentSeries ℂ :=
    ⟨rawCoeff I β, h_pwo I β⟩
  let mkNovikov (I : σ →₀ ℕ) : TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy :=
    { coeff := mkLaurent I
      finite_lt := fun E => by
        obtain ⟨C, hC⟩ := hcompat E
        have hfin : (ι ⁻¹' (Subtype.val ''
            {c : QW | cb I c ≠ 0 ∧ wt c ≤ C})).Finite :=
          ((hfin_cb I C).image Subtype.val).preimage hι.injOn
        refine hfin.subset ?_
        intro β ⟨hβne, hE⟩
        have h_ex : ∃ n : ℤ, rawCoeff I β n ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hβne
          exact HahnSeries.ext (funext hall)
        obtain ⟨n, hn⟩ := h_ex
        have hcond : (m₀ : ℤ) ∣ n ∧ ∃ c : QW, (c : Amb) = ι β := by
          by_contra hnc
          apply hn
          simp only [rawCoeff, hnc, ↓reduceDIte]
        let c : QW := hcond.2.choose
        have hc_eq : (c : Amb) = ι β := hcond.2.choose_spec
        have hwt : wt c ≤ C := hC β c hc_eq hE
        have hcoef_ne : cb I c ≠ 0 := by
          intro hzero
          apply hn
          dsimp only [rawCoeff]
          rewrite [dite_eq_left hcond]
          change lc (n / m₀) (cb I c) = 0
          rw [hzero, hlc_zero]
        exact ⟨c, ⟨hcoef_ne, hwt⟩, hc_eq⟩ }
  let s : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy) := mkNovikov
  refine ⟨s, ?_⟩
  intro I β n
  change ((MvPowerSeries.coeff I s).coeff β).coeff n = rawCoeff I β n
  exact congrArg (fun t : TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy =>
    (t.coeff β).coeff n) (MvPowerSeries.coeff_apply s I)

private theorem isNovikovImage_exists_gen
    {R : Type} [CommRing R]
    {S₀ : Type} [AddCommMonoid S₀] [Module R S₀] {GS : ℤ → Submodule R S₀}
    (hS_int : DirectSum.IsInternal GS)
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb} {wt : QW →+ ℝ}
    {MY : Type} [AddCommMonoid MY] (ι : MY →+ Amb) (hι : Function.Injective ι)
    (energy : MY →+ ℝ)
    (hcompat : ∀ E : ℝ, ∃ C : ℝ, ∀ (β : MY) (c : QW), (c : Amb) = ι β → energy β < E →
      wt c ≤ C)
    {σ : Type} (cb : (σ →₀ ℕ) → QW → S₀)
    (lc : ℤ → S₀ → ℂ) (m₀ : ℕ)
    (hlc_zero : ∀ k, lc k 0 = 0)
    (hlc_add : ∀ k a b, lc k (a + b) = lc k a + lc k b)
    (hlc : ∀ (w : ℤ) (y : S₀), y ∈ GS w → ∃ k₀ : ℤ, ∀ k < k₀, lc k y = 0)
    (hfin_cb : ∀ (I : σ →₀ ℕ) (C : ℝ), {c : QW | cb I c ≠ 0 ∧ wt c ≤ C}.Finite) :
    ∃ s : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy),
      open Classical in
      ∀ (I : σ →₀ ℕ) (β : MY) (n : ℤ),
        ((MvPowerSeries.coeff I s).coeff β).coeff n =
          if h : (m₀ : ℤ) ∣ n ∧ ∃ c : QW, (c : Amb) = ι β then
            lc (n / m₀) (cb I h.2.choose)
          else 0 := by
  have hlc_all : ∀ y : S₀, ∃ k₀ : ℤ, ∀ k < k₀, lc k y = 0 := by
    intro y
    obtain ⟨z, rfl⟩ := hS_int.2 y
    induction z using DirectSum.induction_on with
    | zero => exact ⟨0, fun k _ => hlc_zero k⟩
    | of w g =>
      simpa [DirectSum.coeAddMonoidHom_of] using hlc w g.1 g.2
    | add a b ha hb =>
      rcases ha with ⟨k₁, hk₁⟩
      rcases hb with ⟨k₂, hk₂⟩
      refine ⟨min k₁ k₂, fun k hk => ?_⟩
      rw [map_add, hlc_add,
        hk₁ k (lt_of_lt_of_le hk (min_le_left _ _)),
        hk₂ k (lt_of_lt_of_le hk (min_le_right _ _)), add_zero]
  exact isNovikovImage_exists_aux ι hι energy hcompat cb lc m₀ hlc_zero hlc_all hfin_cb

/-- Every element `x` of a cone-bulk completion `S₀[[Q_W, b]]` has a Novikov image in
`S = K[[M_Y]][[t̃]]` (`IsNovikovImage`), provided (i) each `lc k` (the coefficient of `a^k`)
vanishes on a homogeneous element of `S₀` for all `k` below a bound depending on the element,
(ii) `ι : M_Y → Amb` is injective, and (iii) curve classes `ι β ∈ Q_W` of bounded energy have
bounded weight. -/
@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image_exists"]
theorem isNovikovImage_exists
    {S₀ : Type} [CommRing S₀] [Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb} {degM : QW →+ ℤ}
    {wt : QW →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S₀ GS QW degM wt d)
    (lc : ℤ → S₀ →ₗ[ℂ] ℂ) (m₀ : ℕ)
    (hlc : ∀ (w : ℤ) (y : S₀), y ∈ GS w → ∃ k₀ : ℤ, ∀ k < k₀, lc k y = 0)
    {MY : Type} [AddCommMonoid MY] (ι : MY →+ Amb) (hι : Function.Injective ι)
    (energy : MY →+ ℝ)
    (hcompat : ∀ E : ℝ, ∃ C : ℝ, ∀ (β : MY) (c : QW), (c : Amb) = ι β → energy β < E →
      wt c ≤ C)
    {σ : Type} (hb : σ → {a : ℕ // 0 < a}) (heven : ∀ H, Even (d (hb H)))
    (x : degreewiseBulkCoordinateCompletion data.quotData) :
    ∃ s : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy),
      IsNovikovImage data lc m₀ ι energy hb heven x s := by
  exact isNovikovImage_exists_gen (R := ℂ) (coneBulkCompletionData_isInternal data)
    ι hι energy hcompat
    (fun I c => coneBulkCoefficient data c
      (I.mapDomain (fun H => (⟨hb H, heven H⟩ : {a : {n : ℕ // 0 < n} // Even (d a)})), ∅) x)
    (fun k y => lc k y) m₀
    (fun k => map_zero (lc k)) (fun k a b => map_add (lc k) a b) hlc
    (fun I C => coneBulkCoefficient_support_le_weight_finite data
      (I.mapDomain (fun H => (⟨hb H, heven H⟩ : {a : {n : ℕ // 0 < n} // Even (d a)})), ∅) x C)

end HodgeAtoms
