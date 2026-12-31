module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.uniqueness

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

section RawTerm

variable {A H D I L J : Type*} [CommRing A] [Algebra ℚ A] [Ring H] [Module A H]
  [Zero D] [LinearOrder I] [LinearOrder J]

/-- The raw summand is additive in the positive input. -/
private theorem rawTerm_add [AddCommMonoid L] (bulkDegree : J → ℤ) (exponent : D → L)
    (character : D → A) (b : Module.Basis I A H) (deg : I → ℕ) (B : H ≃ₗ[A] Module.Dual A H)
    (cor : D → ℕ → List H → Module.Dual A H) (τ : L → (J →₀ ℕ) → H)
    (v v' : L → (J →₀ ℕ) → Polynomial H) (l : L) (m : J →₀ ℕ) (z : ℤ)
    (t : D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ)))) :
    ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ (v + v') l m z t =
      ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v l m z t +
        ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v' l m z t := by
  simp only [ordinaryFourierSolutionRawTerm_def]
  split_ifs
  · exact (add_zero _).symm
  · rw [← add_smul, Pi.add_apply, Pi.add_apply, Polynomial.coeff_add, map_add, Finsupp.add_apply,
      add_mul, mul_add]

/-- The raw summand is compatible with scalars in the positive input. -/
private theorem rawTerm_smul [AddCommMonoid L] (bulkDegree : J → ℤ) (exponent : D → L)
    (character : D → A) (b : Module.Basis I A H) (deg : I → ℕ) (B : H ≃ₗ[A] Module.Dual A H)
    (cor : D → ℕ → List H → Module.Dual A H) (τ : L → (J →₀ ℕ) → H) (c : A)
    (v : L → (J →₀ ℕ) → Polynomial H) (l : L) (m : J →₀ ℕ) (z : ℤ)
    (t : D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ)))) :
    ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ (c • v) l m z t =
      c • ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v l m z t := by
  simp only [ordinaryFourierSolutionRawTerm_def]
  split_ifs
  · exact (smul_zero _).symm
  · rw [smul_smul, Pi.smul_apply, Pi.smul_apply, Polynomial.coeff_smul, map_smul,
      Finsupp.smul_apply, smul_eq_mul]
    congr 1
    ring

/-- Translation of the positive input translates the raw summand. -/
private theorem rawTerm_shift [AddCommGroup L] (bulkDegree : J → ℤ) (exponent : D → L)
    (character : D → A) (b : Module.Basis I A H) (deg : I → ℕ) (B : H ≃ₗ[A] Module.Dual A H)
    (cor : D → ℕ → List H → Module.Dual A H) (τ : L → (J →₀ ℕ) → H) (δ : L)
    (v : L → (J →₀ ℕ) → Polynomial H) (l : L) (m : J →₀ ℕ) (z : ℤ)
    (d : D) (k : ℕ) (a : I) (x : L) (n : J →₀ ℕ) (factors : List (I × (L × (J →₀ ℕ)))) :
    ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ
        (fun y => v (y - δ)) l m z (d, k, a, (x, n), factors) =
      ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v (l - δ) m z
        (d, k, a, (x - δ, n), factors) := by
  simp only [ordinaryFourierSolutionRawTerm_def]
  have hiff : exponent d + (((x, n) :: factors.map Prod.snd).map Prod.fst).sum ≠ l ↔
      exponent d + (((x - δ, n) :: factors.map Prod.snd).map Prod.fst).sum ≠ l - δ := by
    simp only [List.map_cons, List.sum_cons]
    rw [not_iff_not, eq_sub_iff_add_eq]
    constructor <;> intro h <;> rw [← h] <;> abel
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (h₁.imp_left hiff.mp) h₂
  · exact absurd (h₂.imp_left hiff.mpr) h₁
  · rfl

end RawTerm

variable (Y : SmoothProjectiveComplexVariety) {L J : Type} [LinearOrder J]
  (bulkDegree : J → ℤ)

/-- Ordinary Fourier solution values add in the positive input. -/
@[blueprint "ordinary_fourier_solution_value_add"]
theorem ordinaryFourierSolutionValue_add [AddCommMonoid L]
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    {v v' : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)}
    {out out' : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out)
    (h' : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v' out') :
    OrdinaryFourierSolutionValue Y bulkDegree exponent character τ (v + v') (out + out') := by
  obtain ⟨B, cor, hin, hv⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ v out).mp h
  obtain ⟨B', cor', hin', hv'⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ v' out').mp h'
  obtain ⟨rfl, rfl⟩ := (ordinaryFundamentalSolutionInputs_unique_and_unit Y).1 B B' cor cor' hin hin'
  refine (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ _ _).mpr
    ⟨B, cor, hin, fun N b deg hb l m z => ?_⟩
  have h₁ := hv N b deg hb l m z
  have h₂ := hv' N b deg hb l m z
  have hterm := funext (rawTerm_add bulkDegree exponent character b deg B cor τ v v' l m z)
  dsimp only at h₁ h₂ ⊢
  rw [hterm]
  refine ⟨(h₁.1.union h₂.1).subset (Function.support_add _ _), ?_⟩
  rw [finsum_add_distrib h₁.1 h₂.1]
  exact congrArg₂ (· + ·) h₁.2 h₂.2

/-- Ordinary Fourier solution values are compatible with complex scalars. -/
@[blueprint "ordinary_fourier_solution_value_smul"]
theorem ordinaryFourierSolutionValue_smul [AddCommMonoid L]
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (c : ℂ)
    {v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)}
    {out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out) :
    OrdinaryFourierSolutionValue Y bulkDegree exponent character τ (c • v) (c • out) := by
  obtain ⟨B, cor, hin, hv⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ v out).mp h
  refine (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ _ _).mpr
    ⟨B, cor, hin, fun N b deg hb l m z => ?_⟩
  have h₁ := hv N b deg hb l m z
  have hterm := funext (rawTerm_smul bulkDegree exponent character b deg B cor τ c v l m z)
  dsimp only at h₁ ⊢
  rw [hterm]
  refine ⟨h₁.1.subset (Function.support_const_smul_subset c _), ?_⟩
  rw [← smul_finsum' c h₁.1]
  exact congrArg (c • ·) h₁.2

/-- Translating the positive input translates the ordinary Fourier solution value. -/
@[blueprint "ordinary_fourier_solution_value_shift"]
theorem ordinaryFourierSolutionValue_shift [AddCommGroup L]
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (δ : L)
    {v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)}
    {out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out) :
    OrdinaryFourierSolutionValue Y bulkDegree exponent character τ
      (fun l => v (l - δ)) (fun l => out (l - δ)) := by
  obtain ⟨B, cor, hin, hv⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ v out).mp h
  refine (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ _ _).mpr
    ⟨B, cor, hin, fun N b deg hb l m z => ?_⟩
  have h₁ := hv N b deg hb (l - δ) m z
  let e : (effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N × (L × (J →₀ ℕ)) ×
      List (Fin N × (L × (J →₀ ℕ)))) ≃ _ :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodCongr (Equiv.prodCongr (Equiv.subRight δ) (Equiv.refl _)) (Equiv.refl _))))
  have hterm : ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ
      (fun y => v (y - δ)) l m z =
      ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v (l - δ) m z ∘
        e := by
    funext t
    obtain ⟨d, k, a, ⟨x, n⟩, factors⟩ := t
    exact rawTerm_shift bulkDegree exponent character b deg B cor τ δ v l m z d k a x n factors
  dsimp only at h₁ ⊢
  rw [hterm]
  refine ⟨?_, ?_⟩
  · rw [Function.support_comp_eq_preimage]
    exact h₁.1.preimage e.injective.injOn
  · exact h₁.2.trans (finsum_comp_equiv e).symm

end HodgeAtoms
