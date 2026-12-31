module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.GetD
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.fixed_class_polynomiality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- A restricted product coefficient with a nontrivial unit variable vanishes: the blocks of
insertions contain at least one unit, there are at least four markings, and the genus-zero
unit axiom kills the primary correlator. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.restricted_unit_vanishing"]
theorem restrictedProductCoefficient_unit_vanishing
    (Y : SmoothProjectiveComplexVariety) (s m : ℕ)
    (ψ : Fin (s + 1) → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
    (δ : effectiveNumericalCurveClasses Y.structureMap)
    (α β γ :
      ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
    (ex : Option {i : Fin (s + 1) // m < i.val} →₀ ℕ) (hex : 0 < ex none) :
    restrictedProductCoefficient Y s m ψ δ α β γ ex = 0 := by
  classical
  unfold restrictedProductCoefficient
  dsimp only
  set blocks : List (⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) :=
    List.replicate (ex none) (DirectSum.of (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 0
      ((TopCat.of (ComplexPoint Y.over)).singularCohomologyZeroOne (k := ℂ))) ++
      ((Finset.univ : Finset {i : Fin (s + 1) // m < i.val}).sort (· ≤ ·)).flatMap
        fun i => List.replicate (ex (some i)) (ψ i.val) with blocks_eq
  have hbl : 1 ≤ blocks.length := by
    rw [blocks_eq]
    simp only [List.length_append, List.length_replicate]
    omega
  have h4 : 4 ≤ 3 + blocks.length := by omega
  let p : Fin (3 + blocks.length) := Fin.natAdd 3 ⟨0, hbl⟩
  have hp : Fin.append ![α, β, γ] blocks.get p =
      DirectSum.of _ 0
        (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Y.over))) := by
    rw [show p = Fin.natAdd 3 ⟨0, hbl⟩ from rfl, Fin.append_right, List.get_eq_getElem]
    subst blocks
    have hlen : 0 < (List.replicate (ex none)
        (DirectSum.of (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 0
          ((TopCat.of (ComplexPoint Y.over)).singularCohomologyZeroOne (k := ℂ)))).length := by
      simp [List.length_replicate]
      omega
    rw [List.getElem_append_left hlen, List.getElem_replicate]
  have hzero : ∑ cl ∈ (representedStableMapHomologyClasses_finite Y δ).toFinset,
      primaryCorrelator Y (3 + blocks.length) cl (Fin.append ![α, β, γ] blocks.get) = 0 :=
    Finset.sum_eq_zero fun cl _ =>
      primaryCorrelator_eq_zero_of_unit Y (3 + blocks.length) h4 cl _ p hp
  rw [numericalPrimaryCorrelator_eq_sum Y (3 + blocks.length) δ
      (representedStableMapHomologyClasses_finite Y δ).toFinset
      (fun t => (Set.Finite.mem_toFinset _)) (Fin.append ![α, β, γ] blocks.get)]
  rw [hzero, zero_div]

end HodgeAtoms
