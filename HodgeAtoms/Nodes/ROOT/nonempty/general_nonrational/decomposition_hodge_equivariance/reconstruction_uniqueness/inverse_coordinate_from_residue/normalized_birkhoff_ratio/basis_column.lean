module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.finsum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear

public noncomputable section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical
namespace HodgeAtoms

/-- Compute a constant column by expanding its input in a finite basis. -/
theorem ordinaryFourierSolutionValue_basis_column
    (Y : SmoothProjectiveComplexVariety)
    {L J K : Type} [AddCommGroup L] [LinearOrder J] [Fintype K] [Nonempty K]
    (θ : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (ch : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (b : Module.Basis K ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (col : K → L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hc : ∀ i, OrdinaryFourierSolutionValue Y θ exponent ch τ
      (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (b i) else 0) (col i))
    (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    OrdinaryFourierSolutionValue Y θ exponent ch τ
      (fun l m => if l = 0 ∧ m = 0 then Polynomial.C x else 0)
      (fun l m z => ∑ i, b.repr x i • col i l m z) := by
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let inp (y : H) (l : L) (m : J →₀ ℕ) : Polynomial H :=
    if l = 0 ∧ m = 0 then Polynomial.C y else 0
  let v (i : K) := b.repr x i • inp (b i)
  let w (i : K) := b.repr x i • col i
  have hv (i : K) : OrdinaryFourierSolutionValue Y θ exponent ch τ (v i) (w i) :=
    ordinaryFourierSolutionValue_smul Y θ exponent ch τ (b.repr x i) (hc i)
  have hsum := ordinaryFourierSolutionValue_finsum Y θ exponent ch τ v w hv
    (fun _ _ => Set.finite_univ.subset (Set.subset_univ _))
    (fun _ _ => Set.finite_univ.subset (Set.subset_univ _))
  have hin : (fun l m => ∑ᶠ i, v i l m) = inp x := by
    funext l m
    rw [finsum_eq_sum_of_fintype]
    by_cases hl : l = 0 ∧ m = 0
    · simp only [v, Pi.smul_apply, inp, if_pos hl, Polynomial.smul_C, ← map_sum, b.sum_repr]
    · simp [v, inp, hl]
  rw [hin] at hsum
  simpa only [finsum_eq_sum_of_fintype, w, Pi.smul_apply] using hsum
end HodgeAtoms
