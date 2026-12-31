module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries.numerical_correlator_degree
import HodgeAtoms.Blueprint.Attr
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
import Mathlib.CategoryTheory.MarkovCategory.Basic
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.Topology.Category.Profinite.Nobeling.ZeroLimit
import Mathlib.Topology.List

@[expose] public section

open AlgebraicGeometry AlgebraicTopology
open scoped DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring

/-- The numerical curve degree and the bulk monomial degree add up to the degree
of the three insertions minus twice the target dimension. -/
@[blueprint "bulk_correlator_degree"]
theorem bulkCorrelatorCoefficient_degree
    (Y : SmoothProjectiveComplexVariety) {J : Type} [Fintype J] [LinearOrder J]
    (φ : J → ⨁ r : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r)
    (deg : J → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (i j k : J) (d : effectiveNumericalCurveClasses Y.structureMap) (I : J →₀ ℕ)
    (hne : bulkCorrelatorCoefficient Y φ deg hφ i j k d I ≠ 0) :
    let N := TopologicalSpace.dim Y.over.left
    actualNovikovGrading Y.over N d + Finsupp.weight (fun t => 2 - (deg t : ℤ)) I =
      (deg i : ℤ) + deg j + deg k - 2 * (N : ℤ) := by
  have hinst : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      Y.structureMap := inferInstanceAs
    (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  letI : IsProper (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.structureMap)
  letI : Smooth (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (Smooth Y.structureMap)
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
    (Y.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      Y.structureMap)
  have hmapof : ∀ (f : ∀ r : ℕ,
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r →+
        ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
      (n : ℕ) (x : Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n),
      DirectSum.map f (DirectSum.of _ n x) = DirectSum.of _ n (f n x) :=
    fun f n x => DirectSum.map_of f n x
  have hγ : ∀ t, ∃ a, bulkCorrelatorInsertion Y φ t = DirectSum.of _ (deg t) a := by
    intro t
    obtain ⟨a, ha⟩ := hφ t
    simp only [bulkCorrelatorInsertion, ha]
    exact ⟨_, hmapof _ _ _⟩
  have hℓ : ∃ ℓ, bulkProfile ℓ = (I : J → ℕ) ∧
      numericalPrimaryCorrelator Y (3 + ∑ t, I t) d
        (Fin.append ![bulkCorrelatorInsertion Y φ i, bulkCorrelatorInsertion Y φ j,
          bulkCorrelatorInsertion Y φ k]
          (fun a => bulkCorrelatorInsertion Y φ (ℓ a))) ≠ 0 := by
    have hne' := hne
    simp only [bulkCorrelatorCoefficient, bulkCoefficient] at hne'
    obtain ⟨ℓ, hℓmem, hℓne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
    have hprofile : bulkProfile ℓ = (I : J → ℕ) :=
      (Finset.mem_filter.mp hℓmem).2
    refine ⟨ℓ, hprofile, fun h0 => hℓne ?_⟩
    simp [h0]
  obtain ⟨ℓ, hprofile, hcorr⟩ := hℓ
  have hdim : ((deg i + deg j + deg k +
      ∑ a : Fin (∑ t, I t), deg (ℓ a) : ℕ) : ℤ) =
      2 * ((TopologicalSpace.dim Y.over.left : ℤ) +
        numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left)
          (TopologicalSpace.dim Y.over.left) d +
        ((3 + ∑ t, I t : ℕ) : ℤ) - 3) := by
    let D : Fin (3 + ∑ t, I t) → ℕ :=
      Fin.append ![deg i, deg j, deg k] (fun a => deg (ℓ a))
    have hv : ∀ t, ∃ x,
        (Fin.append ![bulkCorrelatorInsertion Y φ i, bulkCorrelatorInsertion Y φ j,
          bulkCorrelatorInsertion Y φ k]
          (fun a => bulkCorrelatorInsertion Y φ (ℓ a))) t =
          DirectSum.of (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (D t) x := by
      intro t
      refine Fin.addCases (fun i0 => ?_) (fun i0 => ?_) t
      · have hD : D (Fin.castAdd _ i0) = ![deg i, deg j, deg k] i0 := by simp [D]
        rw [hD]
        fin_cases i0
        · obtain ⟨a, ha⟩ := hγ i
          exact ⟨a, by simp only [Fin.append_left]; exact ha⟩
        · obtain ⟨a, ha⟩ := hγ j
          exact ⟨a, by simp only [Fin.append_left]; exact ha⟩
        · obtain ⟨a, ha⟩ := hγ k
          exact ⟨a, by simp only [Fin.append_left]; exact ha⟩
      · have hD : D (Fin.natAdd 3 i0) = deg (ℓ i0) := by simp [D]
        rw [hD]
        obtain ⟨a, ha⟩ := hγ (ℓ i0)
        exact ⟨a, by simp only [Fin.append_right]; exact ha⟩
    choose A hA using hv
    rw [show (Fin.append ![bulkCorrelatorInsertion Y φ i, bulkCorrelatorInsertion Y φ j,
        bulkCorrelatorInsertion Y φ k]
        (fun a => bulkCorrelatorInsertion Y φ (ℓ a))) =
        fun t => DirectSum.of (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (D t) (A t) from funext hA] at hcorr
    have h := numericalPrimaryCorrelator_degree Y (TopologicalSpace.dim Y.over.left)
      _ d D A hcorr
    have hsum : (∑ t, D t) = deg i + deg j + deg k +
        ∑ a : Fin (∑ t, I t), deg (ℓ a) := by
      rw [Fin.sum_univ_add]
      simp only [D, Fin.append_left, Fin.append_right]
      simp [Fin.sum_univ_three]
    rw [hsum] at h
    exact h
  have hgrad : actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) d =
      2 * numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left)
        (TopologicalSpace.dim Y.over.left) d := by
    simp [actualNovikovGrading, numericalTangentFirstChernDegree,
      Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials.gradingOfCurveMonomials,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have hweight : Finsupp.weight (fun t => 2 - (deg t : ℤ)) I =
      2 * (∑ t, (I t : ℤ)) - ∑ t, (I t : ℤ) * (deg t : ℤ) := by
    rw [Finsupp.weight_eq_sum]
    have h : (∑ t, I t • (2 - (deg t : ℤ))) =
        ∑ t, (2 * (I t : ℤ) - (I t : ℤ) * (deg t : ℤ)) :=
      Finset.sum_congr rfl fun t _ => by rw [nsmul_eq_mul]; ring
    rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsumdeg : (∑ a : Fin (∑ t, I t), (deg (ℓ a) : ℤ)) =
      ∑ t, (I t : ℤ) * (deg t : ℤ) := by
    have h1 : (∑ a : Fin (∑ t, I t), deg (ℓ a)) = ∑ t, I t * deg t := by
      rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin (∑ t, I t))))
        (g := ℓ) (f := fun a => deg (ℓ a))]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hmem : ∀ a ∈ Finset.univ.filter (fun a => ℓ a = t), deg (ℓ a) = deg t :=
        fun a ha => by rw [(Finset.mem_filter.mp ha).2]
      rw [Finset.sum_congr rfl hmem, Finset.sum_const, nsmul_eq_mul]
      congr 1
      exact (show (Finset.univ.filter (fun a => ℓ a = t)).card =
        bulkProfile ℓ t from rfl).trans (congrFun hprofile t)
    exact_mod_cast h1
  show actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) d +
      Finsupp.weight (fun t => 2 - (deg t : ℤ)) I =
    (deg i : ℤ) + deg j + deg k -
      2 * ((TopologicalSpace.dim Y.over.left : ℕ) : ℤ)
  rw [hgrad, hweight]
  push_cast at hdim
  rw [hsumdeg] at hdim
  linarith

end HodgeAtoms
