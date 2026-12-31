module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative

public section

open AlgebraicGeometry

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- The family of bulk derivatives of a solution value: for every bulk direction
`a`, the left derivative of the output is again a solution value, for a positive
input `v' a` supported where `(l, m + e_a)` lies in the support submonoid `A`,
homogeneous of weight `2 - θ a`, vanishing on monomials repeating an odd bulk
variable, and supported in the cone above `A`. -/
@[blueprint "master_fourier_homogeneous_input_values_bulk_family"]
theorem ordinaryFourierSolutionBulkFamily
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of ℂ))]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (θ : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (wtL : L →+ ℤ) (cone : Set L) :
    character 0 = 1 →
    (∀ d d', character (d + d') = character d * character d') →
    (∀ d d', exponent (d + d') = exponent d + exponent d') →
    (∀ d, exponent d = 0 → d = 0) →
    (∀ x : L, {d | exponent d = x}.Finite) →
    (∀ d, (exponent d, 0) ∈ A) →
    (∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite) →
    (∀ l m, (l, m) ∉ A → τ l m = 0) →
    (∀ l m, (l, m) ∉ A → v l m = 0) →
    τ 0 0 = 0 →
    (∀ l m, (∃ j, Odd (θ j) ∧ 1 < m j) → τ l m = 0) →
    (∀ l m, (∃ j, Odd (θ j) ∧ 1 < m j) → v l m = 0) →
    (∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * θ j))) →
    OrdinaryFourierSolutionValue Y θ exponent character τ v out →
    (∀ d, wtL (exponent d) = 2 *
      numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left)
        (TopologicalSpace.dim Y.over.left) d) →
    (∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (n : ℤ) + wtL l + (m.sum fun j e => (e : ℤ) * θ j) = 2) →
    (∀ (l : L) (m : J →₀ ℕ) (k n : ℕ), ((v l m).coeff k) n ≠ 0 →
      (n : ℤ) + 2 * (k : ℤ) + wtL l + (m.sum fun j e => (e : ℤ) * θ j) = 0) →
    (∀ l m, (l, m) ∈ A → l ∈ cone) →
    ∃ v' : J → L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
      ∀ a : J,
        OrdinaryFourierSolutionValue Y θ exponent character τ (v' a)
          (fun l m z => fourierLeftBulkCoefficient θ a m •
            out l (m + Finsupp.single a 1) (z - 1)) ∧
        (∀ l m, (l, m + Finsupp.single a 1) ∉ A → v' a l m = 0) ∧
        (∀ (l : L) (m : J →₀ ℕ) (k n : ℕ), ((v' a l m).coeff k) n ≠ 0 →
          (n : ℤ) + 2 * (k : ℤ) + wtL l + (m.sum fun j e => (e : ℤ) * θ j) = 2 - θ a) ∧
        (∀ l m, (∃ j, Odd (θ j) ∧ 1 < m j) → v' a l m = 0) ∧
        (∀ l m, v' a l m ≠ 0 → l ∈ cone) := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hout hwtL htauW hvW hcone
  have hC := ordinaryFourierSolutionBulkDerivative Y θ exponent character A τ v out
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hout wtL hwtL htauW hvW
  choose v' hv' using hC
  refine ⟨v', fun a => ⟨(hv' a).1, (hv' a).2.1, (hv' a).2.2.1, (hv' a).2.2.2, ?_⟩⟩
  intro l m hlm
  by_contra hl
  exact hlm ((hv' a).2.1 l m (fun hmem => hl (hcone l (m + Finsupp.single a 1) hmem)))

end HodgeAtoms
