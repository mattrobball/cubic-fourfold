module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.extend_exponents
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.glue.setup

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- Restricting an ordinary Fourier solution value from the ambient numerical curve group to
the effective curve submonoid. -/
theorem ordinaryFourierSolutionValue_restrict_submonoid
    (Z : SmoothProjectiveComplexVariety)
    {J : Type} [LinearOrder J] (θ : J → ℤ)
    (χ : effectiveNumericalCurveClasses Z.structureMap → ℂ)
    (τ_grp : (glueCurveGroup Z × ℤ) → (J →₀ ℕ) →
      OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
    (v_grp : (glueCurveGroup Z × ℤ) → (J →₀ ℕ) →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ))
    (out_grp : (glueCurveGroup Z × ℤ) → (J →₀ ℕ) → ℤ →
      OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
    (hτ : ∀ (x : glueCurveGroup Z × ℤ), x.1 ∉ effectiveNumericalCurveClasses Z.structureMap →
      ∀ m, τ_grp x m = 0)
    (hv : ∀ (x : glueCurveGroup Z × ℤ), x.1 ∉ effectiveNumericalCurveClasses Z.structureMap →
      ∀ m, v_grp x m = 0)
    (h : OrdinaryFourierSolutionValue Z θ
      (fun d : effectiveNumericalCurveClasses Z.structureMap => (d.val, 0))
      χ τ_grp v_grp out_grp) :
    OrdinaryFourierSolutionValue Z θ
      (fun d : effectiveNumericalCurveClasses Z.structureMap => (d, 0))
      χ
      (fun x : effectiveNumericalCurveClasses Z.structureMap × ℤ =>
        τ_grp (x.1.val, x.2))
      (fun x : effectiveNumericalCurveClasses Z.structureMap × ℤ =>
        v_grp (x.1.val, x.2))
      (fun x : effectiveNumericalCurveClasses Z.structureMap × ℤ =>
        out_grp (x.1.val, x.2)) := by
  let D := effectiveNumericalCurveClasses Z.structureMap
  let e : (D × ℤ) →+ (glueCurveGroup Z × ℤ) :=
    { toFun := fun x => (x.1.val, x.2)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he : Function.Injective e := by
    intro a b h
    have h1 : a.1.val = b.1.val := congrArg (fun z : glueCurveGroup Z × ℤ => z.1) h
    have h2 : a.2 = b.2 := congrArg (fun z : glueCurveGroup Z × ℤ => z.2) h
    exact Prod.ext (Subtype.ext h1) h2
  have ht : ∀ x : glueCurveGroup Z × ℤ, x ∉ Set.range e → τ_grp x = 0 := by
    intro x hx
    funext m
    by_cases hmem : x.1 ∈ D
    · exact absurd ⟨(⟨x.1, hmem⟩, x.2), rfl⟩ hx
    · exact hτ x hmem m
  have hv' : ∀ x : glueCurveGroup Z × ℤ, x ∉ Set.range e → v_grp x = 0 := by
    intro x hx
    funext m
    by_cases hmem : x.1 ∈ D
    · exact absurd ⟨(⟨x.1, hmem⟩, x.2), rfl⟩ hx
    · exact hv x hmem m
  have hres := ordinaryFourierSolutionValue_restrict Z
    (bulkDegree := θ)
    (exponent := fun d : D => (d, 0))
    (character := χ)
    (e := e) (he := he)
    (τ' := τ_grp) (v' := v_grp) (out' := out_grp) ht hv' h
  dsimp only [D] at hres
  have hcomp : (τ_grp ∘ e) =
      fun x : effectiveNumericalCurveClasses Z.structureMap × ℤ => τ_grp (x.1.val, x.2) := rfl
  have hcompv : (v_grp ∘ e) =
      fun x : effectiveNumericalCurveClasses Z.structureMap × ℤ => v_grp (x.1.val, x.2) := rfl
  have hcompo : (out_grp ∘ e) =
      fun x : effectiveNumericalCurveClasses Z.structureMap × ℤ => out_grp (x.1.val, x.2) := rfl
  convert hres using 1
  · exact hcomp
  · exact hcompv
  · exact hcompo

end HodgeAtoms
