module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.quantum
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.numerical_bulk_series_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.quantum_product_basis_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.signed_bulk_substitution_correlator_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.quantum_product_constants_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.correlator_comparison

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

local notation "J" => Fin (L + 1)
local notation "H" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
local notation "D" => (effectiveNumericalCurveClasses Y.structureMap : Type)
local notation "ringY" => bulkSeriesRing Y A hA L φ deg hφ hunit
local notation "C" => numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit

/-- At the weight prescribed by the curve and profile, the quantum product
on two coordinate vectors gives the ordinary descendant product coordinates. -/
theorem quantumProduct_basis_numericalCoefficient
    (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H)
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (i j l : J) (d : D) (m : J →₀ ℕ) (hm : ∀ t, (deg t : ZMod 2) = 1 → m t ≤ 1) :
    let e := DirectSum.congrLinearEquiv fun n =>
      (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv
    let b := (quantumPoincareBasis Y φ).1.map e
    let w := novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) d +
      Finsupp.weight (fun t => 2 - (deg t : ℤ)) m
    C ((quantumProduct Y A hA L φ deg hφ hunit).1 (Pi.single i 1) (Pi.single j 1) l)
      w ⟨m, hm⟩ d =
      b.repr (bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
        (b i) (decide (deg i % 2 = 1)) (b j) d m) l := by
  intro e b w
  let R := novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA
  let scalar := ringY.2.1.1.comp (algebraMap ℂ R)
  let c := bulkCorrelatorSeries Y A hA L φ deg hφ hunit i j
  let P (k : J) := (quantumPoincareBasis Y φ).1.repr ((quantumPoincareBasis Y φ).2.1 k) l
  obtain ⟨ha, hz, hs⟩ := numericalBulkSeriesCoefficient_linear Y A hA L φ deg hφ hunit d
  let read : ringY.1 →+ ℂ :=
    { toFun := fun x => C x w ⟨m, hm⟩ d
      map_zero' := hz _ _
      map_add' := fun x y => ha x y _ _ }
  have hprod : (quantumProduct Y A hA L φ deg hφ hunit).1 (Pi.single i 1) (Pi.single j 1) l =
      ∑ k : J, scalar (P k) * c k := by
    rw [quantumProduct_basis_formula Y A hA L φ deg hφ hunit i j, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (ringY.2.1.2 (algebraMap ℂ R (P k)) (c k)).symm
  have hread (k : J) : read (c k) = bulkCorrelatorCoefficient Y φ deg hφ i j k d m := by
    change C (bulkCorrelatorSeries Y A hA L φ deg hφ hunit i j k) w ⟨m, hm⟩ d = _
    rw [bulkCorrelatorSeries_numericalCoeff]
    split
    · rfl
    · rename_i h
      symm
      by_contra hne
      exact h (bulkCorrelatorCoefficient_degree Y φ deg hφ i j k d m hne)
  have hadm : ∀ t, Odd (deg t) → m t ≤ 1 := fun t ht => hm t ht.natCast_zmod_two
  rw [hprod, bulkProdOrd_eq_sum_bulkCorrelatorCoefficient Y φ deg hφ hunit B cor hIn i j d m,
    map_sum, Finsupp.finsetSum_apply]
  change read (∑ k : J, scalar (P k) * c k) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have heval : read (scalar (P k) * c k) = P k * read (c k) := hs _ _ _ _
  rw [heval, hread, if_pos hadm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  change _ = _ * ((quantumPoincareBasis Y φ).1.map e).repr (e ((quantumPoincareBasis Y φ).2.1 k)) l
  rw [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

end HodgeAtoms
