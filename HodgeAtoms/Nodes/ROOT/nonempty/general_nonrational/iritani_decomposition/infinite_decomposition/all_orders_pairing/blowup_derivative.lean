module

public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.bulk_derivative.images
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.reindex_translate
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.reindex_image

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical
namespace HodgeAtoms

/-- Derivative images in the blowup chamber pass to the Laurent chart. The
substitution forgets the second exponent, but is injective on the chamber. -/
theorem blowup_derivative_reindex (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (sub : L →+ L × ℤ) (hi : Function.Injective sub)
    (τ₀ τ₁ : L × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v₀ v₁ : L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (ht₀ : FourierCoefficientReindex (fun l => (l, (0 : ℤ))) τ τ₀)
    (ht₁ : FourierCoefficientReindex sub τ τ₁)
    (hv₀ : FourierCoefficientReindex (fun l => (l, (0 : ℤ))) v v₀)
    (hv₁ : FourierCoefficientReindex sub v v₁) :
    (∀ a, FourierCoefficientReindex (fun l : L × ℤ => sub l.1)
      (bulkVPrime Y theta (fun d => (exponent d, 0)) character b deg B cor τ₀ v₀ a)
      (bulkVPrime Y theta (fun d => sub (exponent d)) character b deg B cor τ₁ v₁ a)) ∧
    (∀ (η : L × ℤ →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
      (∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v l m = 0) →
      (∀ l, η (sub l) = η (l, 0)) →
      FourierCoefficientReindex (fun l : L × ℤ => sub l.1)
        (divisorVPrime Y theta (fun d => (exponent d, 0)) character b deg B cor η D τ₀ v₀)
        (divisorVPrime Y theta (fun d => sub (exponent d)) character b deg B cor η D τ₁ v₁)) := by
  let incl := AddMonoidHom.inl L ℤ
  have hincl : Function.Injective incl := fun _ _ h =>
    congrArg (fun l : L × ℤ => l.1) h
  have transfer (f : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (f₀ f₁ : L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) (hf₀ : FourierCoefficientReindex incl f f₀)
      (hf₁ : FourierCoefficientReindex sub f f₁) :
      FourierCoefficientReindex (fun l : L × ℤ => sub l.1) f₀ f₁ :=
    (fourierCoefficientReindex_comp_on_image hf₀ (fun l => sub l.1) hi f₁).mpr hf₁
  constructor
  · intro a
    let f := bulkVPrime Y theta exponent character b deg B cor τ v a
    obtain ⟨g, hg⟩ := fourierCoefficientReindex_exists_of_injective hincl f
    obtain ⟨h, hh⟩ := fourierCoefficientReindex_exists_of_injective hi f
    have h₀ := eq_bulkVPrime_of_reindex Y theta exponent character b deg B cor hIn
      τ v f a rfl incl hincl τ₀ v₀ g ht₀ hv₀ hg
    have h₁ := eq_bulkVPrime_of_reindex Y theta exponent character b deg B cor hIn
      τ v f a rfl sub hi τ₁ v₁ h ht₁ hv₁ hh
    subst g h
    exact transfer f _ _ hg hh
  · intro η D hodd hη
    let f := divisorVPrime Y theta exponent character b deg B cor (η.comp incl) D τ v
    obtain ⟨g, hg⟩ := fourierCoefficientReindex_exists_of_injective hincl f
    obtain ⟨h, hh⟩ := fourierCoefficientReindex_exists_of_injective hi f
    have h₀ := eq_divisorVPrime_of_reindex Y theta exponent character b deg B cor hIn
      τ v f hodd (η.comp incl) D incl hincl η (fun _ => rfl) τ₀ v₀ g ht₀ rfl hv₀ hg
    have h₁ := eq_divisorVPrime_of_reindex Y theta exponent character b deg B cor hIn
      τ v f hodd (η.comp incl) D sub hi η hη τ₁ v₁ h ht₁ rfl hv₁ hh
    subst g h
    exact transfer f _ _ hg hh

end HodgeAtoms
