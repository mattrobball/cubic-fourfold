module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.z_bulk_series_operations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.graded_basis_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.homogeneous
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.numerical_bulk_series_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.signed_coordinate_contraction.single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.product_extensions.graded_product_descent.z_bulk_series_parity_and_include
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

/-- A divisor is even, so left multiplication by its lift uses the ordinary
matrix action on the right argument and has scalar-weighted basis columns. -/
theorem quantumDModule_divisor_expansion
    (ξ : (TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) :
    let read : (Q).1 → S := fun a =>
      (actualZBulkSeriesRing_eq_quantumDModule_fst Y A hA L φ deg hφ hunit).symm ▸ a
    let scalar := actualZBulkSeriesRingScalar Y A hA L φ deg hφ hunit
    let x := (quantumPoincareBasis Y φ).1.repr (DirectSum.of _ 2
      ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) 2).symm.toLinearEquiv ξ))
    let b (i : J) : J → (Q).1 := Pi.single i 1
    let act := (Q).2.1 (quantumDModuleDegreeTwoLift Y A hA L φ deg hφ hunit ξ)
    (∀ (j l : J), read (act (b j) l) =
      ∑ i : J, scalar (x i) * read ((Q).2.1 (b i) (b j) l)) ∧
    (∀ (f : J → (Q).1) (l : J), read (act f l) =
      ∑ j : J, read (f j) * read (act (b j) l)) := by
  intro read scalar x b act
  letI := actualNovikovGradedAlgebra Y A hA L φ deg hφ hunit
  let ops := zBulkSeriesOperations (R := Λ) nvPieces δ ε laws.1 laws.2
  let twist : J → S →+ S := fun i => ops.2.2.2 (ε i)
  let K : J → J → J → S := fun i j l => ops.1
    ((quantumProduct Y A hA L φ deg hφ hunit).1 (Pi.single i 1) (Pi.single j 1) l)
  have ht (i : J) : twist i 1 = 1 :=
    (zBulkSeriesOperations_twist_laws (R := Λ) nvPieces δ ε laws.1 laws.2).2.1 _
  have hk (i j l : J) : read ((Q).2.1 (b i) (b j) l) = K i j l := by
    change signedCoordinateContraction twist K (Pi.single i 1) (Pi.single j 1) l = _
    rw [signedCoordinateContraction_single, ht, one_mul, one_mul]
  have ha (f : J → (Q).1) (l : J) : read (act f l) =
      ∑ i : J, ∑ j : J, (scalar (x i) * twist i (read (f j))) * K i j l := by
    rfl
  have col (j l : J) : read (act (b j) l) = ∑ i : J, scalar (x i) * K i j l := by
    rw [ha]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [show read (b j j) = 1 by unfold b; rw [Pi.single_eq_same]; rfl, ht, mul_one]
    · intro a _ h
      rw [show read (b j a) = 0 by unfold b; rw [Pi.single_eq_of_ne h]; rfl,
        map_zero, mul_zero, zero_mul]
  constructor
  · intro j l
    simp only [hk, col]
  intro f l
  rw [ha, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [col, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : deg i = 2
  · have he : ε i = 0 := by change (deg i : ZMod 2) = 0; rw [hi]; decide
    have ht0 : twist i (read (f j)) = read (f j) := by
      unfold twist
      rw [he]
      exact (zBulkSeriesOperations_twist_laws (R := Λ) nvPieces δ ε laws.1 laws.2).2.2.1 _
    have hc : scalar (x i) * read (f j) = read (f j) * scalar (x i) :=
      (zBulkSeriesRing (R := Λ) nvPieces δ ε laws.1 laws.2).1.2.1.2
        (algebraMap ℂ Λ (x i)) (read (f j))
    rw [ht0, hc, mul_assoc]
  · have hz : x i = 0 := gradedBasis_repr_of_ne (quantumPoincareBasis Y φ).1 deg
      (quantumPoincareBasis_homogeneous Y φ deg hφ) 2 _ i hi
    rw [hz, map_zero, zero_mul, zero_mul, mul_zero]

end HodgeAtoms
