module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.Valuation.ValuationRing

public noncomputable section

namespace HodgeAtoms

/-- The comparison `Ψ̄ = Φ ∘ A⁻¹`, `Φ = B ⊕ ⨁ⱼ Cⱼ`, after extension of scalars to the Laurent
coefficients, as a relation in weight `w`: `s = ∑ σᵢ A(tᵢ)` is sent to
`(∑ σᵢ B(tᵢ), (∑ σᵢ Cⱼ(tᵢ))ⱼ)`, with homogeneous Laurent scalars `σᵢ` and completed points `tᵢ`. -/
@[blueprint "laurent_fourier_comparison"]
def LaurentFourierComparison {V Ft FX FZ E : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace Ft] [TopologicalSpace FX] [TopologicalSpace FZ]
    [AddCommMonoid E] {J : Type} [LinearOrder J]
    {G : Σ' (carrier : ℤ → Submodule ℂ V) (levels : ∀ w, ℕ → Submodule ℂ (carrier w)),
      ∀ w, Antitone (levels w)}
    {XT : ℤ → Submodule ℂ (E → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing Ft ℂ))}
    {XB : ℤ → Submodule ℂ (E → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FX ℂ))}
    {ZB : ℤ → Submodule ℂ (E → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FZ ℂ))} {r : ℕ}
    (maps : FourierProjectionMaps G XT XB ZB r)
    (substitution : E → E) (allowed : Set E) (degree : E → ℤ) (bulk : J → ℤ) (w : ℤ)
    (s : E → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing Ft ℂ))
    (e : E → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FX ℂ))
    (f : Fin (r - 1) → E → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FZ ℂ)) : Prop :=
  ∃ (n : ℕ) (u : Fin n → ℤ)
    (t : ∀ i, (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 (u i)) (G.2.1 (u i))
      (G.2.2 (u i))).lim)
    (σ : Fin n → E → (J →₀ ℕ) → Polynomial ℂ)
    (a sT : Fin n → E → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing Ft ℂ))
    (sB : Fin n → E → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FX ℂ))
    (sZ : Fin (r - 1) → Fin n → E → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FZ ℂ)),
    (∀ i, FourierChamberScalarWeight allowed degree bulk (w - u i) (σ i) ∧
      FourierCoefficientReindex substitution (maps.blowup (u i) (t i)).val (a i) ∧
      FourierChamberScalarAction (H := OrdinaryCohomologyRing Ft ℂ) bulk (σ i) (a i) (sT i) ∧
      FourierChamberScalarAction (H := OrdinaryCohomologyRing FX ℂ) bulk (σ i)
        (maps.base (u i) (t i)).val (sB i) ∧
      ∀ j, FourierChamberScalarAction (H := OrdinaryCohomologyRing FZ ℂ) bulk (σ i)
        (maps.center j (u i) (t i)).val (sZ j i)) ∧
    s = ∑ i, sT i ∧ e = ∑ i, sB i ∧ ∀ j, f j = ∑ i, sZ j i

end HodgeAtoms
