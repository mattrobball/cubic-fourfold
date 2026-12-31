module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.z_bulk_series_operations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_coefficient_api.operations.shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_coefficient_api.operations.derivation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.qdm_coefficients_ops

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
    (m : (ℕ × effectiveNumericalCurveClasses Y.structureMap) ×
      (({i : Fin (L + 1) // Even (deg i)} →₀ ℕ) × Finset {i : Fin (L + 1) // Odd (deg i)}))
local notation "Λ" => novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA
local notation "nvPieces" => actualNovikovPieces Y A hA
local notation "δ" => (fun i => 2 - (deg i : ℤ))
local notation "ε" => (fun i => (deg i : ZMod 2))
local notation "laws" => actualNovikovGradedAlgebra_spec Y A hA L φ deg hφ hunit
local notation "eqR" => actualZBulkSeriesRing_eq_actualNovikovPieces Y A hA L φ deg hφ hunit
local notation "κ" => actualZBulkSignedNovikovCoefficient Y A hA L φ deg hφ hunit

local notation "Q" => quantumDModule Y A hA L φ deg hφ hunit
local notation "S" => actualZBulkSeriesRing Y A hA L φ deg hφ hunit

attribute [local irreducible] novikovRing zBulkSeriesRing zBulkSeriesOperations quantumProduct

/-- On signed coordinates the connection is the product with the lifted divisor
plus the shifted numerical character, with no derivative at loop power zero. -/
theorem quantumDModule_nablaQ_signed
    (ξ : (TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (f : Fin (L + 1) → (Q).1) (j : Fin (L + 1)) :
    letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
    letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    letI : SecondCountableTopology (ComplexPoint Y.over) :=
      ComplexPoint.secondCountableTopology Y.over
    let read : (Q).1 → S := fun a =>
      (actualZBulkSeriesRing_eq_quantumDModule_fst Y A hA L φ deg hφ hunit).symm ▸ a
    let n := read ((Q).2.2.2.2.2.2.1 ξ f j)
    let b := read ((Q).2.1 (quantumDModuleDegreeTwoLift Y A hA L φ deg hφ hunit ξ) f j)
    let c := Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2
      ξ m.1.2.1
    κ (w + 2) ((m.1.1 + 1, m.1.2), m.2) n =
        c * κ w m (read (f j)) + κ (w + 2) ((m.1.1 + 1, m.1.2), m.2) b ∧
      κ w ((0, m.1.2), m.2) n = κ w ((0, m.1.2), m.2) b := by
  intro read n b c
  letI := actualNovikovGradedAlgebra Y A hA L φ deg hφ hunit
  let deriv := novikovNumericalCharacterDerivation Y A hA ξ
  let D := deriv.choose
  have hD (v : ℤ) (a : Λ) (ha : a ∈ nvPieces v) : D a ∈ nvPieces v := by
    rw [actualNovikovPieces_def] at ha ⊢
    apply Submodule.mem_comap.mpr
    apply TauCeti.NovikovSeries.mem_gradeBy_iff.mpr
    intro u hu
    apply TauCeti.NovikovSeries.mem_gradeBy_iff.mp (Submodule.mem_comap.mp ha)
    apply TauCeti.NovikovSeries.mem_support.mpr
    rw [TauCeti.NovikovSeries.mem_support] at hu
    intro hzero
    apply hu
    change (D a).1.coeff u = 0
    change a.1.coeff u = 0 at hzero
    rw [deriv.choose_spec a u, hzero, mul_zero]
  let x := read (f j)
  let y : S := Eq.rec (motive := fun (U : RingCat) _ => (U : Type))
    ((zBulkSeriesRing (R := Λ) nvPieces δ ε laws.1 laws.2).2.2.1
      D hD (eqR ▸ x)) (eqR).symm
  let z := (zBulkSeriesOperations (R := Λ) nvPieces δ ε laws.1 laws.2).2.1 ⊥
  let zy : S := Eq.rec (motive := fun (U : RingCat) _ => (U : Type))
    (z * (eqR ▸ y)) (eqR).symm
  have hn : n = zy + b := by
    unfold b quantumDModuleDegreeTwoLift
    rw [← compD_eq_cochainModelComparison_symm ℂ (TopCat.of (ComplexPoint Y.over)) 2,
      ← CategoryTheory.Iso.refl_trans ((HomologicalComplex.homologyFunctor (ModuleCat ℂ)
        (ComplexShape.up ℕ) 2).mapIso (Classical.choose (betti_hc_cochain_comparison ℂ)
          (TopCat.of (ComplexPoint Y.over))))]
    rfl
  have hy : κ w m y = c * κ w m x :=
    actualZBulkSignedNovikovCoefficient_coeffDeriv Y A hA L φ deg hφ hunit w m x ξ hD
  have hz := actualZBulkSignedNovikovCoefficient_mul_z Y A hA L φ deg hφ hunit w m y
  rw [hn, actualZBulkSignedNovikovCoefficient_add, actualZBulkSignedNovikovCoefficient_add]
  exact ⟨congrArg (· + _) (hz.1.trans hy), (congrArg (· + _) hz.2).trans (zero_add _)⟩

end HodgeAtoms
