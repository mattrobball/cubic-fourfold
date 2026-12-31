module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.ordinary_coordinate_zero
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_ordinary_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.effective_fibre_cone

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


/-- A summand of the exceptional fibre class, in a splitting into two effective classes, is zero or
the exceptional fibre class. -/
@[blueprint "HodgeAtoms.masterExceptionalClass_summand"]
theorem masterExceptionalClass_summand (p p₁ p₂ : D[X, I]) (h : p₁ + p₂ = p)
    (hp : κ[p] = MasterCurveCoordinate.mk 0 0 1 0) :
    κ[p₁] = 0 ∨ κ[p₁] = MasterCurveCoordinate.mk 0 0 1 0 := by
  let e := MasterCurveCoordinate.finAddEquiv N₁[X.over]
  let v := fun d : D[X, I] => (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d).val
  have hsum : v p₁ + v p₂ = (0, ![0, 1, 0]) := by
    have h1 : v p₁ + v p₂ = v p := by
      rw [← h]
      exact (congrArg Subtype.val
        (masterEffectiveOrdinaryCoordinate_add X I r hr hcodim g p₁ p₂)).symm
    have h2 : v p = e (MasterCurveCoordinate.mk 0 0 1 0) := by
      rw [← hp]
      exact (e.apply_symm_apply _).symm
    exact (h1.trans h2).trans (MasterCurveCoordinate.finAddEquiv_apply _)
  have t0 : (v p₁).2 2 = 0 := by
    have h : e (e.symm (v p₁)) = v p₁ := e.apply_symm_apply _
    rw [← h, show e (e.symm (v p₁)) = _ from MasterCurveCoordinate.finAddEquiv_apply _]
    exact seidelEffectiveCoordinate_cocharacter X I r hr hcodim g p₁
  have first : (v p₁).1 + (v p₂).1 = 0 := congrArg Prod.fst hsum
  have c1 := masterEffectiveOrdinaryCoordinate_fibre_cone X I r hr hcodim g p₁ p₂ first
  have c2 := masterEffectiveOrdinaryCoordinate_fibre_cone X I r hr hcodim g p₂ p₁
    ((add_comm _ _).trans first)
  change (v p₁).1 = 0 ∧ 0 ≤ (v p₁).2 0 ∧ 0 ≤ (v p₁).2 0 + (v p₁).2 1 at c1
  change (v p₂).1 = 0 ∧ 0 ≤ (v p₂).2 0 ∧ 0 ≤ (v p₂).2 0 + (v p₂).2 1 at c2
  have s0 : (v p₁).2 0 + (v p₂).2 0 = 0 := congrFun (congrArg Prod.snd hsum) 0
  have s1 : (v p₁).2 1 + (v p₂).2 1 = 1 := congrFun (congrArg Prod.snd hsum) 1
  have z : (v p₁).2 0 = 0 := by omega
  have ext' : ∀ t : ℤ, (v p₁).2 1 = t → v p₁ = (0, ![0, t, 0]) := by
    intro t h
    refine Prod.ext c1.1 (funext fun q => ?_)
    fin_cases q
    · exact z
    · exact h
    · exact t0
  have cases : (v p₁).2 1 = 0 ∨ (v p₁).2 1 = 1 := by omega
  rcases cases with h | h
  · left
    change e.symm (v p₁) = 0
    rw [ext' 0 h, show ((0, ![0, 0, 0]) : N₁[X.over] × (Fin 3 → ℤ)) = 0 from
      Prod.ext rfl (funext fun q => by fin_cases q <;> rfl)]
    exact map_zero _
  · right
    change e.symm (v p₁) = _
    rw [ext' 1 h]
    exact MasterCurveCoordinate.finAddEquiv_symm_apply _

end HodgeAtoms
