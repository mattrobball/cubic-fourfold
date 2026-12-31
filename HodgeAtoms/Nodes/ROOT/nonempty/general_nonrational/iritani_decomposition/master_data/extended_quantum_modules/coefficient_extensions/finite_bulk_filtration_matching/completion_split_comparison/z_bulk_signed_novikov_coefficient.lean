module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.completion_split_comparison.z_bulk_signed_exponent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
public import Mathlib.Basic.Complex.Basic
public import TauCeti.RingTheory.NovikovSeries.Multiplication

public section

namespace HodgeAtoms

/-- Read the Novikov coefficient of the supplied signed z/bulk series at total degree w. -/
@[blueprint "z_bulk_signed_novikov_coefficient"]
noncomputable def zBulkSignedNovikovCoefficient
    {M : Type*} [AddCommMonoid M] {energy : M →+ ℝ}
    (R : Subalgebra ℂ (TauCeti.NovikovSeries ℂ M energy))
    (pieces : ℤ → Submodule ℂ R) [GradedAlgebra pieces] {L : ℕ} (e : Fin L → ℕ)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ i : Fin L, ((2 - (e i : ℤ) : ℤ) : ZMod 2) = (e i : ZMod 2))
    (w : ℤ)
    (m : (ℕ × M) × (({i : Fin L // Even (e i)} →₀ ℕ) × Finset {i : Fin L // Odd (e i)}))
    (hm : ∀ i : WithBot (Fin L),
      Option.elim i 0 (fun k => (e k : ZMod 2)) = 1 → zBulkSignedExponent e m i ≤ 1)
    (x : (zBulkSeriesRing (𝕜 := ℂ) (R := R)
      pieces (fun i => 2 - (e i : ℤ)) (fun i => (e i : ZMod 2)) hEven hParity).1.1) : ℂ :=
  (zBulkSeriesCoefficient (𝕜 := ℂ) (R := R) pieces (fun i => 2 - (e i : ℤ))
    (fun i => (e i : ZMod 2)) hEven hParity w (zBulkSignedExponent e m) hm x).1.coeff m.1.2

theorem zBulkSignedNovikovCoefficient_apply
    {M : Type*} [AddCommMonoid M] {energy : M →+ ℝ}
    (R : Subalgebra ℂ (TauCeti.NovikovSeries ℂ M energy))
    (pieces : ℤ → Submodule ℂ R) [GradedAlgebra pieces] {L : ℕ} (e : Fin L → ℕ)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ i : Fin L, ((2 - (e i : ℤ) : ℤ) : ZMod 2) = (e i : ZMod 2))
    (w : ℤ)
    (m : (ℕ × M) × (({i : Fin L // Even (e i)} →₀ ℕ) × Finset {i : Fin L // Odd (e i)}))
    (hm : ∀ i : WithBot (Fin L),
      Option.elim i 0 (fun k => (e k : ZMod 2)) = 1 → zBulkSignedExponent e m i ≤ 1)
    (x : (zBulkSeriesRing (𝕜 := ℂ) (R := R)
      pieces (fun i => 2 - (e i : ℤ)) (fun i => (e i : ZMod 2)) hEven hParity).1.1) :
    zBulkSignedNovikovCoefficient R pieces e hEven hParity w m hm x =
      (zBulkSeriesCoefficient (𝕜 := ℂ) (R := R) pieces (fun i => 2 - (e i : ℤ))
        (fun i => (e i : ZMod 2)) hEven hParity w (zBulkSignedExponent e m) hm x).1.coeff m.1.2 := by
  rfl

end HodgeAtoms
