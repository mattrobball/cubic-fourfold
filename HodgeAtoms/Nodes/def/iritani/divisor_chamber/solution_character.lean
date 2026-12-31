module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import Mathlib.Tactic

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

open scoped Classical
/-- Scaling every monomial by a multiplicative character trivial on the
Novikov exponents commutes with the ordinary Fourier solution. -/
theorem ordinaryFourierSolutionValue_character (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out)
    (χ : L → (J →₀ ℕ) → ℂ) (h0 : χ 0 0 = 1)
    (hmul : ∀ x y m n, χ (x+y) (m+n) = χ x m * χ y n)
    (hexp : ∀ d, χ (exponent d) 0 = 1) :
    OrdinaryFourierSolutionValue Y bulkDegree exponent character
      (fun x m => χ x m • τ x m) (fun x m => χ x m • v x m)
      (fun x m p => χ x m • out x m p) := by
  obtain ⟨B, cor, hin, hv⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ v out).mp h
  refine (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character _ _ _).mpr
    ⟨B, cor, hin, fun N b deg hb l m z => ?_⟩
  have h₁ := hv N b deg hb l m z
  have hprod (s : List (Fin N × (L × (J →₀ ℕ)))) :
      (s.map fun x => b.repr (χ x.2.1 x.2.2 • τ x.2.1 x.2.2) x.1).prod =
        χ ((s.map Prod.snd).map Prod.fst).sum ((s.map Prod.snd).map Prod.snd).sum *
        (s.map fun x => b.repr (τ x.2.1 x.2.2) x.1).prod := by
    induction s with
    | nil => simp [h0]
    | cons x s ih =>
      simp only [List.map_cons,List.prod_cons,List.sum_cons,hmul,ih]
      rw [map_smul,
        Finsupp.smul_apply,smul_eq_mul]
      ring
  have hterm : ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor
      (fun x m => χ x m • τ x m) (fun x m => χ x m • v x m) l m z =
      χ l m • ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v l m z := by
    funext t
    rw [Pi.smul_apply,ordinaryFourierSolutionRawTerm_def,ordinaryFourierSolutionRawTerm_def]
    dsimp only
    split
    · rw [smul_zero]
    · rename_i he
      push Not at he
      have hχ := congrArg₂ χ he.1.symm he.2.1.symm
      rw [← zero_add ((List.map Prod.snd (t.2.2.2.1 :: t.2.2.2.2.map Prod.snd)).sum),
        hmul,hexp,one_mul,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,hmul] at hχ
      rw [Polynomial.coeff_smul,map_smul,Finsupp.smul_apply,smul_eq_mul,hprod,smul_smul,hχ]
      congr 1
      ring
  dsimp only at h₁ ⊢
  rw [hterm]
  refine ⟨h₁.1.subset (Function.support_const_smul_subset (χ l m) _), ?_⟩
  exact (congrArg (χ l m • ·) h₁.2).trans (smul_finsum' (χ l m) h₁.1)
end HodgeAtoms
