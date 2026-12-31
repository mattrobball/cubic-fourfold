module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_reindex.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.explicit
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.explicit.pole_submonoid
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_reindex

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The identity change of the Novikov exponents, followed by a translation of the family. -/
theorem fourierCoefficientReindex_translate {L M A : Type*} [AddCommGroup L] [AddCommMonoid A]
    (u : L → M → A) (s : L) :
    FourierCoefficientReindex (fun l : L => l + s) u (fun l => u (l - s)) := by
  refine fourierCoefficientReindex_shift (e := fun l : L => l) s ?_
  obtain ⟨o, ho⟩ := fourierCoefficientReindex_exists_of_fibre_finite (exponent := fun l : L => l)
    (v := fun l => u (l - s)) fun l m => (Set.finite_singleton l).subset fun d hd => hd.1
  have h : o = fun l => u (l - s) := funext fun l => funext fun m =>
    fourierCoefficientReindex_apply_of_injective ho (fun _ _ h => h) l m
  rwa [h] at ho

/-- For Novikov exponents with a Laurent variable whose poles are bounded: a family with bounded
poles whose solution value is the left bulk derivative of the value of `v`, shifted by one loop
mode, is `z ∂_a v + (∂_a τ) ⋆_τ v`. -/
theorem eq_bulkVPrime_of_pole_cone
    (Y : SmoothProjectiveComplexVariety)
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {Λ J : Type} [AddCommGroup Λ] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (hchar0 : character 0 = 1)
    (hcharAdd : ∀ d d', character (d + d') = character d * character d')
    (cone : AddSubmonoid Λ) (ρ : Λ × (J →₀ ℕ) →+ ℝ)
    (hρpos : ∀ l m, l ∈ cone → (l ≠ 0 ∨ m ≠ 0) → 0 < ρ (l, m))
    (hρfin : ∀ B : ℝ, {p : Λ × (J →₀ ℕ) | p.1 ∈ cone ∧ ρ p ≤ B}.Finite)
    (hexpAdd : ∀ d d', exponent (d + d') = exponent d + exponent d')
    (hexpZero : ∀ d, d ≠ 0 → (exponent d).1 ≠ 0)
    (hexpFib : ∀ x : Λ × ℤ, {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, (exponent d).1 ∈ cone)
    (bound : Λ → (J →₀ ℕ) → ℕ) (hbound0 : bound 0 0 = 0)
    (hexpLow : ∀ d, -(bound (exponent d).1 0 : ℤ) ≤ (exponent d).2)
    (τ : Λ × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτsupp : ∀ l m, l.1 ∉ cone → τ l m = 0)
    (hτlow : ∀ l m k, k < -(bound l m : ℤ) → τ (l, k) m = 0)
    (hτ0 : ∀ k : ℤ, k ≤ 0 → τ (0, k) 0 = 0)
    (hparity : ∀ (l : Λ × ℤ) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    (v v' : Λ × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : Λ × ℤ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hv : ∀ l m, l.1 ∉ cone → v l m = 0) (hv' : ∀ l m, l.1 ∉ cone → v' l m = 0)
    (hvlow : ∀ l m, ∃ low : ℤ, ∀ k < low, v (l, k) m = 0)
    (hvlow' : ∀ l m, ∃ low : ℤ, ∀ k < low, v' (l, k) m = 0)
    (hodd : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v' l m = 0)
    (hout : OrdinaryFourierSolutionValue Y theta exponent character τ v out)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor) (a : J)
    (hout' : OrdinaryFourierSolutionValue Y theta exponent character τ v'
      (fun l m z => fourierLeftBulkCoefficient theta a m •
        out l (m + Finsupp.single a 1) (z - 1))) :
    v' = bulkVPrime Y theta exponent character b deg B cor τ v a := by
  choose low hlow using hvlow
  choose low' hlow' using hvlow'
  obtain ⟨A, c₀, hAfin, hAcone, hAlow, hAbound, hAv⟩ := exists_poleConeSubmonoid cone ρ hρpos hρfin
    bound hbound0 low
  obtain ⟨ρ', hpos, hmin⟩ := exists_poleConeOrder cone ρ hρpos hρfin
  -- the translate
  let s : Λ × ℤ := (0, (c₀ : ℤ))
  have hs : ∀ (l : Λ) (k : ℤ), ((l, k) : Λ × ℤ) - s = (l, k - c₀) := fun l k =>
    Prod.ext (sub_zero l) rfl
  let V : Λ × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
    fun l => v (l - s)
  let W : Λ × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
    fun l => v' (l - s)
  have hVA : ∀ l m, (l, m) ∉ A → V l m = 0 := by
    rintro ⟨l, k⟩ m h
    show v ((l, k) - s) m = 0
    rw [hs]
    by_cases hl : l ∈ cone
    · exact hlow l m _ (not_le.mp fun hk => h (hAv l hl k m hk))
    · exact hv _ m hl
  have hτA : ∀ l m, (l, m) ∉ A → τ l m = 0 := by
    rintro ⟨l, k⟩ m h
    by_cases hl : l ∈ cone
    · exact hτlow l m k (not_le.mp fun hk => h (hAbound l hl k m hk))
    · exact hτsupp _ m hl
  have hW : W = bulkVPrime Y theta exponent character b deg B cor τ V a := by
    refine eq_bulkVPrime_of_solutionValue Y theta exponent character A τ V (fun l => out (l - s))
      hchar0 hcharAdd hexpAdd hexpFib (fun d => hAbound _ (hexpMem d) _ 0 (hexpLow d))
      hAfin hτA hVA (hτ0 0 le_rfl)
      hparity (ordinaryFourierSolutionValue_shift Y theta exponent character τ s hout) b deg hb B cor
      hIn a ρ' (fun d hd => hpos _ _ 0 (hexpMem d) (Or.inl (Or.inl (hexpZero d hd))))
      ?_ W (fun l m h => hodd (l - s) m h) (fun U hU hUA => hmin U hU (fun t ht => ?_) fun l m => ?_)
      (ordinaryFourierSolutionValue_shift Y theta exponent character τ s hout')
    · rintro ⟨l, k⟩ m hτ
      refine hpos l k m (by_contra fun hl => hτ (hτsupp _ m hl)) ?_
      by_contra h0
      rw [not_or, not_or, not_not, not_not, not_lt] at h0
      exact hτ (by rw [h0.1.1, h0.1.2]; exact hτ0 k h0.2)
    · rcases hUA t ht with h1 | h1
      · exact hAcone _ _ _ h1
      · refine by_contra fun hl => h1 (hv' _ _ ?_)
        show t.1.1 - 0 ∉ cone
        rw [sub_zero]
        exact hl
    · obtain ⟨lo, hlo⟩ := hAlow l (m + Finsupp.single a 1)
      refine ⟨min lo (low' l m), fun k hk hU => ?_⟩
      rcases hUA _ hU with h1 | h1
      · exact hlo k (lt_of_lt_of_le hk (min_le_left _ _)) h1
      · refine h1 ?_
        show v' ((l, k) - s) m = 0
        rw [hs]
        refine hlow' l m _ ?_
        have h2 := lt_of_lt_of_le hk (min_le_right _ _)
        have h3 : (0 : ℤ) ≤ (c₀ : ℤ) := Int.natCast_nonneg _
        omega
  -- translate back
  have hT : FourierCoefficientReindex (AddMonoidHom.id (Λ × ℤ)) τ τ := by
    have h := fourierCoefficientReindex_translate τ (0 : Λ × ℤ)
    simp only [add_zero, sub_zero] at h
    exact h
  have hV : FourierCoefficientReindex (fun l => AddMonoidHom.id (Λ × ℤ) l + s)
      (fun l m => (1 : ℂ) • v l m) V := by
    simp only [one_smul]
    exact fourierCoefficientReindex_translate v s
  have hV' : FourierCoefficientReindex (fun l => AddMonoidHom.id (Λ × ℤ) l + s)
      (fun l m => (1 : ℂ) • bulkVPrime Y theta exponent character b deg B cor τ v a l m)
      (fun l => bulkVPrime Y theta exponent character b deg B cor τ v a (l - s)) := by
    simp only [one_smul]
    exact fourierCoefficientReindex_translate _ s
  have hR := bulkVPrime_reindex Y theta exponent character b deg B cor hIn τ v a
    (AddMonoidHom.id (Λ × ℤ)) (fun _ _ h => h) s 1 τ V hT hV _ hV'
  funext l m
  have h1 := congrFun (congrFun (hW.trans hR.symm) (l + s)) m
  have h2 : v' (l + s - s) m =
      bulkVPrime Y theta exponent character b deg B cor τ v a (l + s - s) m := h1
  rwa [add_sub_cancel_right] at h2

end HodgeAtoms
