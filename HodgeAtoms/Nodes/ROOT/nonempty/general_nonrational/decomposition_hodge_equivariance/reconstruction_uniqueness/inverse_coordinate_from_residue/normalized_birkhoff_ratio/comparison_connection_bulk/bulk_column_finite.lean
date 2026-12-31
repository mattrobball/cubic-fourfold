module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.RingTheory.HahnSeries.Map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_bounds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_pole_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.finite_bulk_derivative_terms

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "HC[" Y "]" => OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Y)) ℂ
/-- The derivative of a column along a bulk point has finitely many contributions when the column is
read from finitely many Laurent rows and the bulk point has bounded poles over the cone. -/
@[blueprint "HodgeAtoms.bulkColumn_derivative_finite"]
theorem bulkColumn_derivative_finite
    (Y : SmoothProjectiveComplexVariety)
    {Λ K : Type} [AddCommGroup Λ] [LinearOrder K]
    (Wdeg : AddSubmonoid Λ) (eW : Wdeg →+ ℝ) (p : K → ZMod 2)
    (ex : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (ρ : Λ × (K →₀ ℕ) →+ ℝ)
    (hρpos : ∀ l m, l ∈ Wdeg → (l ≠ 0 ∨ m ≠ 0) → 0 < ρ (l, m))
    (hρfin : ∀ B : ℝ, {q : Λ × (K →₀ ℕ) | q.1 ∈ Wdeg ∧ ρ q ≤ B}.Finite)
    (hexFib : ∀ x : Λ × ℤ, {d | ex d = x}.Finite) (hexMem : ∀ dd, (ex dd).1 ∈ Wdeg)
    (τ : (Λ × ℤ) → (K →₀ ℕ) → HC[Y])
    (hτ_supp : ∀ l m, l.1 ∉ Wdeg → τ l m = 0) (hτ0 : τ (0, 0) 0 = 0)
    (hbound : ∃ bound : Λ → (K →₀ ℕ) → ℕ, bound 0 0 = 0 ∧
      (∀ dd, -((bound (ex dd).1 0 : ℕ) : ℤ) ≤ (ex dd).2) ∧
      ∀ l m k, k < -((bound l m : ℕ) : ℤ) → τ (l, k) m = 0)
    {J : Type} [Fintype J] {N : ℕ} (e : J ≃ Fin N) (b : Module.Basis (Fin N) ℂ HC[Y])
    (rpr : J → HC[Y] → ℂ) (hrpr : ∀ i y, b.repr y (e i) = rpr i y) (q : J → ℕ)
    (Φ : J → 𝒮(p, eW, A∞)) (v : (Λ × ℤ) → (K →₀ ℕ) → Polynomial HC[Y])
    (hv_supp : ∀ l m, l.1 ∉ Wdeg → v l m = 0)
    (hΦ : ∀ i (d : Wdeg) m k z, ((((Φ i).coeff d).coeff m).coeff k).coeff z =
      if 0 ≤ z then (-1 : ℂ) ^ (oddDegree p m * q i) *
        rpr i ((v (d.val, k) m).coeff z.toNat) else 0)
    (a : K) (l : Λ × ℤ) (m : K →₀ ℕ) :
    {s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
        ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) |
      (ex s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
      v s.2.1.1 s.2.1.2 ≠ 0 ∧
      τ s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
      ∀ y ∈ s.2.2.2, τ y.1 y.2 ≠ 0}.Finite := by
  obtain ⟨bound, hb0, hexLow, hτlow⟩ := hbound
  refine finite_bulk_derivative_terms ex τ v a l m
    (finite_admissible_of_pole_cone Y ex Wdeg ρ hρpos hρfin bound hb0 hexFib hexMem hexLow
      τ hτ_supp hτlow hτ0 v hv_supp ?_ l (m + Finsupp.single a 1))
  intro l m
  by_cases hl : l ∈ Wdeg
  · choose lo hlo using fun i => laurentSeries_coeff_low (((Φ i).coeff ⟨l, hl⟩).coeff m)
    refine ⟨-((∑ i, Int.natAbs (lo i) : ℕ) : ℤ), fun k hk => Polynomial.ext fun n => ?_⟩
    rw [Polynomial.coeff_zero]
    refine b.repr.injective (Finsupp.ext fun o => ?_)
    obtain ⟨i, rfl⟩ := e.surjective o
    rw [hrpr, map_zero, Finsupp.zero_apply]
    have hle : Int.natAbs (lo i) ≤ ∑ i, Int.natAbs (lo i) :=
      Finset.single_le_sum (f := fun i => Int.natAbs (lo i)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h0 := hΦ i ⟨l, hl⟩ m k (n : ℤ)
    rw [hlo i k (by omega), ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · exact ⟨0, fun k _ => hv_supp (l, k) m hl⟩

end HodgeAtoms
