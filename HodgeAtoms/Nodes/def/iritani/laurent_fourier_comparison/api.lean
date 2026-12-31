module

public import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
import all HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import Mathlib.CategoryTheory.Action.Basic

public section

namespace HodgeAtoms

/-- The relation `LaurentFourierComparison`, unfolded. -/
theorem laurentFourierComparison_iff {V Ft FX FZ E : Type} [AddCommGroup V] [Module ℂ V]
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
    (f : Fin (r - 1) → E → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FZ ℂ)) :
    LaurentFourierComparison maps substitution allowed degree bulk w s e f ↔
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
    s = ∑ i, sT i ∧ e = ∑ i, sB i ∧ ∀ j, f j = ∑ i, sZ j i := by
  rfl

end HodgeAtoms
