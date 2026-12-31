module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries.restricted_series_weighted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.zero_bulk_pairing
public import Mathlib.Data.Finsupp.Interval
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Topology.Category.TopCat.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import Mathlib.RingTheory.MvPowerSeries.Basic

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The coefficient of curve class zero in the restricted correlator series is a constant bulk
polynomial: its only nonzero bulk term is the constant term, the three-point numerical primary
correlator. -/
theorem restrictedCorrelatorSeries_zero_curve
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (x y z : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :
    let T : TopCat := TopCat.of (ComplexPoint Y.over)
    let toHC := complexBettiToTauCeti T
    (restrictedCorrelatorSeries Y A hA s m φ x y z).coeff 0 =
      MvPowerSeries.C (numericalPrimaryCorrelator Y 3 0
        ![toHC x, toHC y, toHC z]) := by
  classical
  intro T toHC
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap)
  let I := Option {i : Fin (s + 1) // m < i.val}
  let φfun : Fin (s + 1) →
      ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) :=
    fun j => toHC (restrictedBulkInsertion Y s φ j)
  ext ex
  rw [restrictedCorrelatorSeries_coeff Y A hA s m φ x y z 0 ex]
  by_cases hex : ex = 0
  · subst hex
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_C]
    exact restrictedProductCoefficient_zero Y s m φfun 0 (toHC x) (toHC y) (toHC z)
  · have hC : MvPowerSeries.coeff ex
        (MvPowerSeries.C (numericalPrimaryCorrelator Y 3 0
          ![toHC x, toHC y, toHC z])) = 0 := by
      rw [MvPowerSeries.coeff_C, if_neg hex]
    rw [hC]
    symm
    unfold restrictedProductCoefficient
    dsimp only
    have hlen : 0 < (List.replicate (ex none)
        (DirectSum.of (fun r : ℕ => ↥(T.singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 0
          (T.singularCohomologyZeroOne (k := ℂ))) ++
        ((Finset.univ : Finset {i : Fin (s + 1) // m < i.val}).sort (· ≤ ·)).flatMap
          (fun i => List.replicate (ex (some i)) (φfun i.val))).length := by
      by_cases hnone : ex none ≠ 0
      · have hpos : 0 < ex none := Nat.pos_of_ne_zero hnone
        rw [List.length_append, List.length_replicate]
        omega
      · have hnone0 : ex none = 0 := not_not.mp hnone
        obtain ⟨i, hi⟩ : ∃ i : {i : Fin (s + 1) // m < i.val}, ex (some i) ≠ 0 := by
          by_contra h
          apply hex
          ext j
          cases j with
          | none => exact hnone0
          | some k =>
              by_contra hk
              exact h ⟨k, hk⟩
        have hi' : ex (some i) ≠ 0 := hi
        have hmem : i ∈ ((Finset.univ : Finset {i : Fin (s + 1) // m < i.val}).sort (· ≤ ·)) := by
          rw [Finset.mem_sort]
          simp
        have hrepl : List.replicate (ex (some i)) (φfun i.val) ∈
            ((Finset.univ : Finset {i : Fin (s + 1) // m < i.val}).sort (· ≤ ·)).map
              (fun i => List.replicate (ex (some i)) (φfun i.val)) := by
          exact List.mem_map.mpr ⟨i, hmem, rfl⟩
        have hne : (List.replicate (ex (some i)) (φfun i.val)).length ≠ 0 := by
          rw [List.length_replicate]
          exact hi'
        have hsum_pos : 0 < (((Finset.univ : Finset {i : Fin (s + 1) // m < i.val}).sort (· ≤ ·)).flatMap
            (fun i => List.replicate (ex (some i)) (φfun i.val))).length := by
          rw [List.length_flatMap]
          apply List.sum_pos_iff_exists_pos_nat.mpr
          refine ⟨(List.replicate (ex (some i)) (φfun i.val)).length,
            List.mem_map.mpr ⟨i, hmem, rfl⟩, ?_⟩
          rw [List.length_replicate]
          exact Nat.pos_of_ne_zero hi'
        rw [List.length_append, List.length_replicate, hnone0, zero_add]
        exact hsum_pos
    have harity : 3 < 3 + (List.replicate (ex none)
        (DirectSum.of (fun r : ℕ => ↥(T.singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 0
          (T.singularCohomologyZeroOne (k := ℂ))) ++
        ((Finset.univ : Finset {i : Fin (s + 1) // m < i.val}).sort (· ≤ ·)).flatMap
          (fun i => List.replicate (ex (some i)) (φfun i.val))).length := by omega
    rw [(degree_zero_primary_correlators Y (TopologicalSpace.dim Y.over.left)).2
      (3 + _) harity]
    simp

end HodgeAtoms
