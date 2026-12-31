module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.curve_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_character.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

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
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "κ[" q "]" =>
  (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val


/-- The characters of the equivariant classes of degree two separate the points of the curve
lattice of the master space. -/
@[blueprint "HodgeAtoms.masterCurveDegreeTwoCharacter_separates"]
theorem masterCurveDegreeTwoCharacter_separates (v : MasterCurveCoordinate N₁[X.over]) (hv : v ≠ 0) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∃ ξ : borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] 2,
      masterCurveDegreeTwoCharacter X I r hr hcodim g ξ v ≠ 0 := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  show ∃ ξ : borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] 2,
    masterCurveDegreeTwoCharacter X I r hr hcodim g ξ v ≠ 0
  by_contra h
  push_neg at h
  have key : ∀ ξ : borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] 2,
      masterCurveDegreeTwoCharacter X I r hr hcodim g ξ v =
        masterNumericalCharacter (W[X, I]).over ξ
          (masterNumericalPairingKernel X.over I r hr hcodim g ξ)
          ((masterCurveCoordinates X.over I r hr hcodim g).symm v) := by
    intro ξ
    obtain ⟨β, hβ⟩ := QuotientAddGroup.mk_surjective
      ((masterCurveCoordinates X.over I r hr hcodim g).symm v)
    have hvβ : v =
        masterCurveCoordinates X.over I r hr hcodim g (QuotientAddGroup.mk β) := by
      have hcong := congrArg (masterCurveCoordinates X.over I r hr hcodim g) hβ
      rw [AddEquiv.apply_symm_apply] at hcong
      exact hcong.symm
    rw [← hβ, hvβ]
    exact (masterCurveDegreeTwoCharacter_mk X I r hr hcodim g ξ β).trans
      (masterNumericalCharacter_mk _ ξ _ β).symm
  have hx : (masterCurveCoordinates X.over I r hr hcodim g).symm v = 0 := by
    refine masterNumericalCharacter_separates (W[X, I]).over
      (masterNumericalPairingKernel X.over I r hr hcodim g) _ fun ξ => ?_
    exact (key ξ).symm.trans (h ξ)
  apply hv
  have hv0 := congrArg (masterCurveCoordinates X.over I r hr hcodim g) hx
  simpa using hv0

end HodgeAtoms
