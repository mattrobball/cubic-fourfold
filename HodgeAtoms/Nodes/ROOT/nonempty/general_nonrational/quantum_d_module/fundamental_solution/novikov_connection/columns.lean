module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.quantum
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.api
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.divisor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.kernel.signed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_coefficient_api.operations.scalar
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

local notation "J" => Fin (L + 1)
local notation "H" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
local notation "D" => (effectiveNumericalCurveClasses Y.structureMap : Type)
local notation "Q" => quantumDModule Y A hA L φ deg hφ hunit
local notation "S" => actualZBulkSeriesRing Y A hA L φ deg hφ hunit
local notation "κ" => actualZBulkSignedNovikovCoefficient Y A hA L φ deg hφ hunit

attribute [local irreducible] novikovRing zBulkSeriesRing quantumProduct quantumDModule actualZBulkSeriesRing

/-- The divisor columns in the signed series ring are exactly the ordinary
product columns, embedded at loop power zero. -/
theorem quantumDModule_divisor_signed
    (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H)
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (ξ : (TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (j l : J) (k : ℕ) (d : D) (m : J →₀ ℕ)
    (hm : TauCeti.OddSquarefree (fun t => (deg t : ZMod 2)) m) :
    let e := DirectSum.congrLinearEquiv fun n =>
      (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv
    let b := (quantumPoincareBasis Y φ).1.map e
    let w := novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) d +
      Finsupp.weight (fun t => 2 - (deg t : ℤ)) m
    let label := ((k, d), (Finsupp.ofSupportFinite (fun t : {t : J // Even (deg t)} => m t.1)
      (Set.finite_univ.subset (Set.subset_univ _)),
      Finset.univ.filter (fun t : {t : J // Odd (deg t)} => m t.1 ≠ 0)))
    let read : (Q).1 → S := fun a =>
      (actualZBulkSeriesRing_eq_quantumDModule_fst Y A hA L φ deg hφ hunit).symm ▸ a
    let act := (Q).2.1 (quantumDModuleDegreeTwoLift Y A hA L φ deg hφ hunit ξ)
    let odd := fun t => decide (deg t % 2 = 1)
    κ (2 * (k : ℤ) + w) label (read (act (Pi.single j 1) l)) =
      if k = 0 then b.repr (∑ i : J, b.repr (DirectSum.of _ 2 ξ) i •
        bulkProdOrd Y b odd B cor (b i) (odd i) (b j) d m) l else 0 := by
  intro e b w label read act odd
  let v := 2 * (k : ℤ) + w
  let C : S →+ ℂ := AddMonoidHom.mk' (κ v label)
    (actualZBulkSignedNovikovCoefficient_add Y A hA L φ deg hφ hunit v label)
  let x := (quantumPoincareBasis Y φ).1.repr (DirectSum.of _ 2
    ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) 2).symm.toLinearEquiv ξ))
  have hx : b.repr (DirectSum.of _ 2 ξ) = x := by
    unfold b
    rw [Module.Basis.map_repr, LinearEquiv.trans_apply]
    have he : e.symm (DirectSum.of _ 2 ξ) = DirectSum.of _ 2
        ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) 2).symm.toLinearEquiv ξ) := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      unfold e
      rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of]
      exact congrArg (DirectSum.of _ 2)
        ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) 2).toLinearEquiv.apply_symm_apply ξ).symm
    rw [he]
  change C (read (act (Pi.single j 1) l)) = _
  refine (congrArg C ((quantumDModule_divisor_expansion Y A hA L φ deg hφ hunit ξ).1 j l)).trans ?_
  rw [map_sum,
    hx, map_sum, Finsupp.finsetSum_apply]
  have hterm (i : J) (y : S) :
      C (actualZBulkSeriesRingScalar Y A hA L φ deg hφ hunit (x i) * y) =
        x i * κ v label y :=
    actualZBulkSignedNovikovCoefficient_scalar_mul Y A hA L φ deg hφ hunit v label y (x i)
  split
  · rename_i hk
    have hv : v = w := by simp [v, hk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hterm, quantumDModule_basis_signed Y A hA L φ deg hφ hunit v i j l k d m (TauCeti.oddSquarefree_iff.mp hm),
      if_pos hk, hv, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact congrArg (x i * ·)
      (quantumProduct_basis_numericalCoefficient Y A hA L φ deg hφ hunit B cor hIn i j l d m (TauCeti.oddSquarefree_iff.mp hm))
  · rename_i hk
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hterm, quantumDModule_basis_signed Y A hA L φ deg hφ hunit v i j l k d m (TauCeti.oddSquarefree_iff.mp hm),
      if_neg hk, mul_zero]

end HodgeAtoms
