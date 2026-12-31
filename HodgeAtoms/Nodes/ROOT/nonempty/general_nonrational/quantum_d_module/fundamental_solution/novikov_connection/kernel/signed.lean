module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.z_bulk_series_operations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.numerical_bulk_series_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_coefficient_api.operations.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.include_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.qdm_coefficients_profile

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.signed_series_coefficient

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.kernel.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

variable
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    (w : ℤ)
local notation "Λ" => novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA
local notation "nvPieces" => actualNovikovPieces Y A hA
local notation "δ" => (fun i => 2 - (deg i : ℤ))
local notation "ε" => (fun i => (deg i : ZMod 2))
local notation "laws" => actualNovikovGradedAlgebra_spec Y A hA L φ deg hφ hunit
local notation "eqR" => actualZBulkSeriesRing_eq_actualNovikovPieces Y A hA L φ deg hφ hunit
local notation "κ" => actualZBulkSignedNovikovCoefficient Y A hA L φ deg hφ hunit

local notation "Q" => quantumDModule Y A hA L φ deg hφ hunit
local notation "S" => actualZBulkSeriesRing Y A hA L φ deg hφ hunit

local notation "J" => Fin (L + 1)

attribute [local irreducible] novikovRing zBulkSeriesRing zBulkSeriesOperations quantumProduct

attribute [local irreducible] quantumDModule actualZBulkSeriesRing
/-- At a signed label, inclusion retains just loop power zero. -/
theorem actualZBulkSignedNovikovCoefficient_include (x : S)
    (k : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (m : J →₀ ℕ) (hm : ∀ t, ε t = 1 → m t ≤ 1) :
    letI := actualNovikovGradedAlgebra Y A hA L φ deg hφ hunit
    let label := ((k, d), (Finsupp.ofSupportFinite (fun t : {t : J // Even (deg t)} => m t.1)
      (Set.finite_univ.subset (Set.subset_univ _)),
      Finset.univ.filter (fun t : {t : J // Odd (deg t)} => m t.1 ≠ 0)))
    let T := (zBulkSeriesRing (R := Λ) nvPieces δ ε laws.1 laws.2).1.1
    ∀ a : (signedSeriesRingData (R := Λ) nvPieces δ ε laws.1 laws.2).1,
      (Eq.rec (motive := fun (U : RingCat) _ => (U : Type)) x eqR : T) =
        (zBulkSeriesOperations (R := Λ) nvPieces δ ε laws.1 laws.2).1 a →
      κ w label x = if k = 0 then
        (signedSeriesCoefficient (R := Λ) nvPieces δ ε laws.1 laws.2 a w ⟨m, hm⟩).1.coeff d
        else 0 := by
  let _ := actualNovikovGradedAlgebra Y A hA L φ deg hφ hunit
  intro label T a ha
  have hi (t : J) : zBulkSignedExponent deg label t = m t := by
    by_cases h : Even (deg t)
    · rw [zBulkSignedExponent_even deg _ ⟨t, h⟩]
      rfl
    · have ho := Nat.not_even_iff_odd.mp h
      have hle := hm t ho.natCast_zmod_two
      rw [zBulkSignedExponent_odd_apply deg _ ⟨t, ho⟩]
      simp only [label, Finset.mem_filter, Finset.mem_univ, true_and]
      split <;> omega
  let I := zBulkSignedExponent deg label
  have hI := zBulkSignedExponent_admissible deg label
  have hinc := zBulkSeriesCoefficient_include (𝕜 := ℂ) (R := Λ) nvPieces δ ε
    laws.1 laws.2 w I hI a m hm hi
  have hb : I ⊥ = k := zBulkSignedExponent_bot deg label
  rw [hb] at hinc
  refine (actualZBulkSignedNovikovCoefficient_read Y A hA L φ deg hφ hunit w label x).trans ?_
  rw [ha, hinc]
  by_cases hk : k = 0
  · rw [ite_eq_left hk, ite_eq_left hk]
  · rw [ite_eq_right hk, ite_eq_right hk]
    exact TauCeti.NovikovSeries.coeff_zero _




/-- The z-extended product of two basis vectors has the old numerical
coefficients at power zero, and vanishes at every positive power. -/
theorem quantumDModule_basis_signed
    (i j l : J) (k : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (m : J →₀ ℕ) (hm : ∀ t, ε t = 1 → m t ≤ 1) :
    let label := ((k, d), (Finsupp.ofSupportFinite (fun t : {t : J // Even (deg t)} => m t.1)
      (Set.finite_univ.subset (Set.subset_univ _)),
      Finset.univ.filter (fun t : {t : J // Odd (deg t)} => m t.1 ≠ 0)))
    let read : (Q).1 → S := fun a =>
      (actualZBulkSeriesRing_eq_quantumDModule_fst Y A hA L φ deg hφ hunit).symm ▸ a
    κ w label (read ((Q).2.1 (Pi.single i 1) (Pi.single j 1) l)) =
      if k = 0 then numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit
        ((quantumProduct Y A hA L φ deg hφ hunit).1 (Pi.single i 1) (Pi.single j 1) l)
        w ⟨m, hm⟩ d else 0 := by
  intro label read
  obtain ⟨a, ha, hc⟩ := quantumDModule_basis_include Y A hA L φ deg hφ hunit i j l
  refine (actualZBulkSignedNovikovCoefficient_include Y A hA L φ deg hφ hunit w
    (read ((Q).2.1 (Pi.single i 1) (Pi.single j 1) l)) k d m hm a ha).trans ?_
  exact congrArg (fun c : ℂ => if k = 0 then c else 0) (hc w m hm d)

end HodgeAtoms
