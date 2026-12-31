module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.uniqueness
import TauCeti.Algebra.BigOperators.Finprod

public section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- For two existing Fourier values it suffices to transport the raw summands
after grouping them. Only the support bounds of the two values are needed. -/
theorem ordinaryFourierSolutionValue_linear_of_fibers
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (δ : Fin N → ℕ) (hδ : ∀ a, ∃ c, b a = DirectSum.of _ (δ a) c)
    (τ τ' : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    {out out' : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out)
    (h' : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ' v out')
    (l : L) (m : J →₀ ℕ) (z : ℤ)
    (s : Finset (J →₀ ℕ)) (a : (J →₀ ℕ) → ℂ)
    {P : Type}
    (π : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N ×
      (L × (J →₀ ℕ)) × List (Fin N × (L × (J →₀ ℕ))) → P)
    (hf : ∀ B cor, OrdinaryFundamentalSolutionInputs Y B cor → ∀ p : P,
      (∑ᶠ t : {t // π t = p}, ordinaryFourierSolutionRawTerm bulkDegree exponent character
          b δ B cor τ' v l m z t.val) =
        ∑ n ∈ s, a n • ∑ᶠ t : {t // π t = p}, ordinaryFourierSolutionRawTerm
          bulkDegree exponent character b δ B cor τ v l n z t.val) :
    out' l m z = ∑ n ∈ s, a n • out l n z := by
  rw [ordinaryFourierSolutionValue_def_rawTerm] at h h'
  obtain ⟨B, cor, hin, hv⟩ := h
  obtain ⟨B', cor', hin', hv'⟩ := h'
  obtain ⟨hB, hcor⟩ := ordinaryFundamentalSolutionInputs_unique Y B B' cor cor' hin hin'
  subst hB
  subst hcor
  let f (n : J →₀ ℕ) := ordinaryFourierSolutionRawTerm bulkDegree exponent character
    b δ B cor τ v l n z
  let F (n : J →₀ ℕ) (p : P) := ∑ᶠ t : {t // π t = p}, f n t.val
  have hs (n : J →₀ ℕ) : (Function.support (f n)).Finite :=
    (hv N b δ hδ l n z).1
  have hfin (n : J →₀ ℕ) : (Function.support (F n)).Finite := by
    refine ((hs n).image π).subset ?_
    intro p hp
    by_contra hnp
    apply hp
    refine finsum_eq_zero_of_forall_eq_zero fun t => ?_
    by_contra ht
    exact hnp ⟨t.val, ht, t.property⟩
  obtain ⟨hf', he'⟩ := hv' N b δ hδ l m z
  rw [he', ← TauCeti.finsum_fiberwise π _ hf']
  simp_rw [hf B cor hin]
  change (∑ᶠ p, ∑ n ∈ s, a n • F n p) = _
  rw [finsum_sum_comm]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [← smul_finsum' (a n) (hfin n), (hv N b δ hδ l n z).2]
    exact congrArg (a n • ·) (TauCeti.finsum_fiberwise π (f n) (hs n))
  · intro n _
    refine (hfin n).subset ?_
    intro p hp hzero
    exact hp (by change a n • F n p = 0; rw [hzero, smul_zero])

end HodgeAtoms
