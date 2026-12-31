module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.pairing_abstract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_kernel_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_reindex
import Mathlib.Algebra.BigOperators.Fin
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.exceptional_leading.effective_coordinates
public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj BigOperators TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}
variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "A" => HomogeneousParameterLocalization ℂ

attribute [local instance] Classical.propDecidable

/-- Pair the negative rational shift against a second family in the indexing
of the ordered Seidel localization formula, with all three section offsets. -/
theorem masterRationalShiftComp_neg_one_pairing_finsum
    (ω : AmpleRealDivisorClass (W[X, I]).scheme) (d : Index → ℕ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
    let coord (e : D[X, I]) : MasterCurveCoordinate N₁[X.over] :=
      (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g e).val
    let label : Fin 3 → MasterFixedComponent := ![.X, .Z, .Xt]
    let δ (j : Fin 3) : MasterCurveCoordinate N₁[X.over] := MasterCurveCoordinate.mk 0 0 0 (-1) + masterSectionClass (label j) 1
    let C : Fin 3 → (L[X, I] →ₗ[ℂ] L[X, I]) :=
      ![masterBulkShiftComponentX X I r hr hcodim g (-1),
        masterBulkShiftComponentZ X I r hr hcodim g (-1),
        masterBulkShiftComponentXt X I r hr hcodim g (-1)]
    let exp (m : BulkMonomial[d]) := bulkIndexExponent (d := d) m
    ∀ (Q : L[X, I] →ₗ[A] L[X, I] →ₗ[A] A) (par flip : L[X, I] →ₗ[ℂ] L[X, I])
      (u v : D[X, I] → BulkMonomial[d] → L[X, I]) (q : D[X, I]) (m : BulkMonomial[d]),
    bulkPairingConvolution d Q par flip
      (masterRationalShiftComp X I r hr hcodim g d (-1) u) v q m =
    ∑ j, ∑ᶠ t : (BulkMonomial[d] × BulkMonomial[d]) × (D[X, I] × D[X, I]),
      if exp t.1.1 + exp t.1.2 = exp m ∧ coord t.2.1 + coord t.2.2 =
          coord q - coord (masterRationalInfinityLine X I r hr hcodim g) - δ j then
        (bulkKoszulSign (fun i => (d i : ℤ))
          ((exp t.1.1).toMultiset.sort (· ≤ ·) ++
            (exp t.1.2).toMultiset.sort (· ≤ ·)).get : A) *
        Q ((par ^ t.1.2.2.card) (C j (u t.2.1 t.1.1))) (flip (v t.2.2 t.1.2))
      else 0 := by
  classical
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
  refine fun Q par flip u v q m => ?_
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := masterEffectiveOrdinaryCoordinate_exists_fibre X I r hr hcodim g
  let cx := masterBulkShiftComponentX X I r hr hcodim g (-1)
  let cz := masterBulkShiftComponentZ X I r hr hcodim g (-1)
  let ct := masterBulkShiftComponentXt X I r hr hcodim g (-1)
  have hc : ∀ a b c : D[X, I], a + c = b + c → a = b := fun _ _ _ => add_right_cancel
  have hs : bulkPairingConvolution d Q par flip
      (masterRationalShiftComp X I r hr hcodim g d (-1) u) v q m =
      bulkPairingConvolution d Q par flip (fun e p => cx (u e p)) v q m +
      bulkPairingConvolution d Q par flip (fun e p => cz (curveTranslate a u e p)) v q m +
      bulkPairingConvolution d Q par flip (fun e p => ct (curveTranslate (b + a) u e p)) v q m := by
    simp only [bulkPairingConvolution_def,
      masterRationalShiftComp_neg_one_eq_translate X I r hr hcodim g d a b ha hb,
      map_add, LinearMap.add_apply, smul_add, Finset.sum_add_distrib, cx, cz, ct]
  have matchTerms {p p' : Prop} {dp : Decidable p} {dp' : Decidable p'} {x : A}
      (h : p ↔ p') : @ite A p dp x 0 = @ite A p' dp' x 0 := by
    by_cases hp : p
    · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
    · rw [ite_eq_right hp, ite_eq_right (mt h.mpr hp)]
  rw [hs, Fin.sum_univ_three]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [bulkPairingConvolution_seidel_finsum]
    refine finsum_congr fun t => ?_
    refine matchTerms (and_congr_right fun _ =>
      (seidelNegCoordMatch_X X I r hr hcodim g q t.2.1 t.2.2).symm)
  · rw [bulkPairingConvolution_seidel_translate d Q par flip u v q m hc a cz]
    refine finsum_congr fun t => ?_
    refine matchTerms (and_congr_right fun _ =>
      (seidelNegCoordMatch_Z X I r hr hcodim g a ha q t.2.1 t.2.2).symm)
  · rw [bulkPairingConvolution_seidel_translate d Q par flip u v q m hc (b + a) ct]
    refine finsum_congr fun t => ?_
    refine matchTerms (and_congr_right fun _ =>
      (seidelNegCoordMatch_Xt X I r hr hcodim g a b ha hb q t.2.1 t.2.2).symm)

end HodgeAtoms
