module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.center_substitution.extend_exponents

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- Transporting the exponent group of an ordinary Fourier solution value along an additive
equivalence and pulling the inputs back along its inverse gives an ordinary Fourier solution
value for the transported exponent. -/
theorem ordinaryFourierSolutionValue_addEquiv
    (Y : SmoothProjectiveComplexVariety)
    {L₁ L₂ J : Type} [AddCommMonoid L₁] [AddCommMonoid L₂] [LinearOrder J]
    (e : L₁ ≃+ L₂)
    (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L₁)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L₁ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L₁ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L₁ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out) :
    OrdinaryFourierSolutionValue Y bulkDegree (fun d => e (exponent d)) character
      (fun l m => τ (e.symm l) m) (fun l m => v (e.symm l) m)
      (fun l m z => out (e.symm l) m z) := by
  have hstep : OrdinaryFourierSolutionValue Y bulkDegree (fun d => e (exponent d)) character
      (Function.extend (e : L₁ → L₂) τ 0) (Function.extend (e : L₁ → L₂) v 0)
      (Function.extend (e : L₁ → L₂) out 0) := by
    simpa only [AddEquiv.coe_toAddMonoidHom] using
      (ordinaryFourierSolutionValue_extend Y bulkDegree exponent character
        e.toAddMonoidHom e.injective h)
  have hτ : Function.extend (e : L₁ → L₂) τ 0 = fun l m => τ (e.symm l) m := by
    funext l m
    have h1 := Function.Injective.extend_apply
      (f := (e : L₁ → L₂)) e.injective τ 0 (e.symm l)
    simpa only [e.apply_symm_apply] using congrFun h1 m
  have hv : Function.extend (e : L₁ → L₂) v 0 = fun l m => v (e.symm l) m := by
    funext l m
    have h1 := Function.Injective.extend_apply
      (f := (e : L₁ → L₂)) e.injective v 0 (e.symm l)
    simpa only [e.apply_symm_apply] using congrFun h1 m
  have hout : Function.extend (e : L₁ → L₂) out 0 =
      fun l m z => out (e.symm l) m z := by
    funext l m z
    have h1 := Function.Injective.extend_apply
      (f := (e : L₁ → L₂)) e.injective out 0 (e.symm l)
    simpa only [e.apply_symm_apply] using congrFun (congrFun h1 m) z
  rwa [hτ, hv, hout] at hstep

end HodgeAtoms
