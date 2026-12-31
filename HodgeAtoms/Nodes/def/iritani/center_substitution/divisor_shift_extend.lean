module

public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.extend_exponents
import HodgeAtoms.Nodes.«def».iritani.center_substitution.convergent_divisor

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

variable (Y : SmoothProjectiveComplexVariety)
local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ

/-- The coefficients of `M(τ)v` vanish outside a submonoid of exponents that contains the curve
monomials and the supports of `τ` and `v`. -/
theorem ordinaryFourierSolutionValue_eq_zero_of_pair_not_mem {L J : Type} [AddCommMonoid L]
    [LinearOrder J] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (K : AddSubmonoid (L × (J →₀ ℕ))) (hexp : ∀ d, (exponent d, 0) ∈ K)
    {τ : L → (J →₀ ℕ) → HC} {v : L → (J →₀ ℕ) → Polynomial HC}
    {out : L → (J →₀ ℕ) → ℤ → HC}
    (hτ : ∀ x, x ∉ K → τ x.1 x.2 = 0) (hv : ∀ x, x ∉ K → v x.1 x.2 = 0)
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out)
    (p : L × (J →₀ ℕ)) (hp : p ∉ K) (z : ℤ) : out p.1 p.2 z = 0 := by
  have h0 : OrdinaryFourierSolutionValue Y bulkDegree exponent character
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ _ => 0) := by
    rw [ordinaryFourierSolutionValue_def_rawTerm] at h ⊢
    obtain ⟨B, cor, hin, -⟩ := h
    refine ⟨B, cor, hin, fun N b deg _ l m z => ?_⟩
    have ht : ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor
        (fun _ _ => (0 : HC)) (fun _ _ => (0 : Polynomial HC)) l m z = fun _ => 0 := by
      funext t
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      split_ifs
      · rfl
      · rw [Polynomial.coeff_zero, map_zero, Finsupp.zero_apply, zero_mul, mul_zero, zero_smul]
    dsimp only
    rw [ht]
    exact ⟨by simp, by simp⟩
  refine ordinaryFourierSolutionValue_congr_of_parts Y bulkDegree exponent character K hexp hτ
    (fun _ _ => rfl) hv (fun _ _ => rfl) p (fun x hx hxy => ?_) h h0 z
  obtain ⟨y, hy, hxy⟩ := hxy
  exact absurd (hxy ▸ K.add_mem hx hy) hp

/-- The same vanishing for the value with the divisor shift. -/
theorem divisorShiftedFourierSolutionValue_eq_zero_of_not_mem {L J : Type} [AddCommMonoid L]
    [LinearOrder J] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (shift : HC) (pairing : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (K : AddSubmonoid (L × (J →₀ ℕ))) (hexp : ∀ d, (exponent d, 0) ∈ K)
    {τ : L → (J →₀ ℕ) → HC} {v : L → (J →₀ ℕ) → Polynomial HC}
    {out : L → (J →₀ ℕ) → ℤ → HC}
    (hτ : ∀ x, x ∉ K → τ x.1 x.2 = 0) (hv : ∀ x, x ∉ K → v x.1 x.2 = 0)
    (h : DivisorShiftedFourierSolutionValue Y bulkDegree exponent shift pairing τ v out)
    (p : L × (J →₀ ℕ)) (hp : p ∉ K) (z : ℤ) : out p.1 p.2 z = 0 := by
  obtain ⟨-, mid, hmid, hout⟩ :=
    (divisorShiftedFourierSolutionValue_def Y bulkDegree exponent shift pairing τ v out).mp h
  have h1 : ∀ z, mid p.1 p.2 z = 0 := fun z =>
    ordinaryFourierSolutionValue_eq_zero_of_pair_not_mem Y bulkDegree exponent _ K hexp
      (fun x hx => by
        have h0 : ¬ (x.1 = 0 ∧ x.2 = 0) := fun h => hx (by
          have : x = 0 := Prod.ext h.1 h.2
          rw [this]; exact K.zero_mem)
        rw [ite_eq_right h0]
        exact hτ x hx) hv hmid p hp z
  rw [(hout p.1 p.2 z).2]
  simp only [h1, mul_zero, finsum_zero]

/-- The value with the divisor shift extends by zero along an injective change of exponents. -/
theorem divisorShiftedFourierSolutionValue_extend {L L' J : Type} [AddCommMonoid L]
    [AddCommMonoid L'] [LinearOrder J] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (shift : HC) (pairing : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (e : L →+ L') (he : Function.Injective e)
    {τ : L → (J →₀ ℕ) → HC} {v : L → (J →₀ ℕ) → Polynomial HC}
    {out : L → (J →₀ ℕ) → ℤ → HC}
    (h : DivisorShiftedFourierSolutionValue Y bulkDegree exponent shift pairing τ v out) :
    DivisorShiftedFourierSolutionValue Y bulkDegree (fun d => e (exponent d)) shift pairing
      (Function.extend (e : L → L') τ 0) (Function.extend (e : L → L') v 0)
      (Function.extend (e : L → L') out 0) := by
  obtain ⟨h0, mid, hmid, hout⟩ :=
    (divisorShiftedFourierSolutionValue_def Y bulkDegree exponent shift pairing τ v out).mp h
  have he0 : ∀ l, e l = 0 ↔ l = 0 := fun l => by rw [← map_zero e, he.eq_iff]
  refine (divisorShiftedFourierSolutionValue_def Y bulkDegree _ shift pairing _ _ _).mpr
    ⟨?_, Function.extend (e : L → L') mid 0, ?_, ?_⟩
  · rw [← map_zero e, he.extend_apply]
    exact h0
  · have h1 := ordinaryFourierSolutionValue_extend Y bulkDegree exponent _ e he hmid
    refine Eq.mp (congrArg (fun t => OrdinaryFourierSolutionValue Y bulkDegree
      (fun d => e (exponent d)) (fun d => Complex.exp (pairing d)) t _ _) ?_) h1
    funext l' m
    by_cases hl : ∃ l, e l = l'
    · obtain ⟨l, rfl⟩ := hl
      simp only [he.extend_apply, he0]
    · rw [Function.extend_apply' _ _ _ hl, Function.extend_apply' _ _ _ hl]
      have : l' ≠ 0 := fun h => hl ⟨0, by rw [map_zero, h]⟩
      simp [this]
  · intro l' m p
    by_cases hl : ∃ l, e l = l'
    · obtain ⟨l, rfl⟩ := hl
      simp only [he.extend_apply]
      exact hout l m p
    · rw [Function.extend_apply' _ _ _ hl, Function.extend_apply' _ _ _ hl]
      simp

end HodgeAtoms
