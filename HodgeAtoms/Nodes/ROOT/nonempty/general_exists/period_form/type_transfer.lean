module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType

public section

namespace HodgeAtoms

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℕ}

/-- The derivation given by the complex structure commutes with pullback along a complex linear
map. -/
theorem alternatingDerivation_comp_of_complex_linear (A : W →L[ℝ] V)
    (hA : ∀ w, A (Complex.I • w) = Complex.I • A w) (φ : V [⋀^Fin m]→L[ℝ] ℂ) :
    (Complex.I • ContinuousLinearMap.id ℝ W).alternatingDerivation (φ.compContinuousLinearMap A) =
      ((Complex.I • ContinuousLinearMap.id ℝ V).alternatingDerivation φ).compContinuousLinearMap A :=
  ContinuousLinearMap.alternatingDerivation_compContinuousLinearMap (fun w => (hA w).symm) φ

/-- The type equation of a form passes to its pullback along a complex linear map. -/
theorem typeEquation_comp (A : W →L[ℝ] V) (hA : ∀ w, A (Complex.I • w) = Complex.I • A w)
    {c c' : ℂ} {φ : V [⋀^Fin m]→L[ℝ] ℂ}
    (h : (Complex.I • ContinuousLinearMap.id ℝ V).alternatingDerivation
        ((Complex.I • ContinuousLinearMap.id ℝ V).alternatingDerivation φ) =
      c • (Complex.I • ContinuousLinearMap.id ℝ V).alternatingDerivation φ + c' • φ) :
    (Complex.I • ContinuousLinearMap.id ℝ W).alternatingDerivation
        ((Complex.I • ContinuousLinearMap.id ℝ W).alternatingDerivation
          (φ.compContinuousLinearMap A)) =
      c • (Complex.I • ContinuousLinearMap.id ℝ W).alternatingDerivation
        (φ.compContinuousLinearMap A) + c' • φ.compContinuousLinearMap A := by
  rw [alternatingDerivation_comp_of_complex_linear A hA,
    alternatingDerivation_comp_of_complex_linear A hA, h]
  rfl

/-- If the pullback of a form along a surjective complex linear map satisfies the type equation, then
so does the form. -/
@[blueprint "nl_type_equation_descends"]
theorem typeEquation_of_comp (A : W →L[ℝ] V) (hA : ∀ w, A (Complex.I • w) = Complex.I • A w)
    (hsurj : Function.Surjective A) {c c' : ℂ} {φ : V [⋀^Fin m]→L[ℝ] ℂ}
    (h : (Complex.I • ContinuousLinearMap.id ℝ W).alternatingDerivation
        ((Complex.I • ContinuousLinearMap.id ℝ W).alternatingDerivation
          (φ.compContinuousLinearMap A)) =
      c • (Complex.I • ContinuousLinearMap.id ℝ W).alternatingDerivation
        (φ.compContinuousLinearMap A) + c' • φ.compContinuousLinearMap A) :
    (Complex.I • ContinuousLinearMap.id ℝ V).alternatingDerivation
        ((Complex.I • ContinuousLinearMap.id ℝ V).alternatingDerivation φ) =
      c • (Complex.I • ContinuousLinearMap.id ℝ V).alternatingDerivation φ + c' • φ := by
  rw [alternatingDerivation_comp_of_complex_linear A hA,
    alternatingDerivation_comp_of_complex_linear A hA] at h
  ext v
  choose w hw using fun j => hsurj (v j)
  have h1 := congrArg (fun ψ : W [⋀^Fin m]→L[ℝ] ℂ => ψ w) h
  obtain rfl : (fun j => A (w j)) = v := funext hw
  exact h1

end HodgeAtoms
