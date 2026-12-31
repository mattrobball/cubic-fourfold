module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form.api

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


/-- The integral over one fixed component vanishes when one of the two classes restricts to zero on
that component. -/
@[blueprint "HodgeAtoms.seidelComponentForm_eq_zero"]
theorem seidelComponentForm_eq_zero (k : ℤ) (j : Fin 3) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ x y : L[X, I], ∀ v ∈ ({x, y} : Set L[X, I]),
      (let u := masterBorelRestrictionHom X.over I g v
       (j = 0 → u.1 = 0) ∧ (j = 1 → u.2.1 = 0) ∧ (j = 2 → u.2.2 = 0)) →
      seidelComponentForm X I r hr hcodim g k x y j = 0 := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  intro x y v hv h
  have h' : (j = 0 → (masterBorelRestrictionHom X.over I g v).1 = 0) ∧
      (j = 1 → (masterBorelRestrictionHom X.over I g v).2.1 = 0) ∧
      (j = 2 → (masterBorelRestrictionHom X.over I g v).2.2 = 0) := h
  obtain ⟨h0, h1, h2⟩ := h'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rw [seidelComponentForm_eq]
  fin_cases j <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ']
  · rcases hv with rfl | rfl
    · have hz : (masterBorelRestrictionHom X.over I g v).1 = 0 := h0 (by decide)
      rw [hz, zero_mul, zero_mul, map_zero]
    · have hz : (masterBorelRestrictionHom X.over I g v).1 = 0 := h0 (by decide)
      rw [hz, map_zero, map_zero, mul_zero, map_zero]
  · rcases hv with rfl | rfl
    · have hz : (masterBorelRestrictionHom X.over I g v).2.1 = 0 := h1 (by decide)
      rw [hz, zero_mul, zero_mul, map_zero]
    · have hz : (masterBorelRestrictionHom X.over I g v).2.1 = 0 := h1 (by decide)
      rw [hz, map_zero, map_zero, mul_zero, map_zero]
  · rcases hv with rfl | rfl
    · have hz : (masterBorelRestrictionHom X.over I g v).2.2 = 0 := h2 (by decide)
      rw [hz, zero_mul, zero_mul, map_zero]
    · have hz : (masterBorelRestrictionHom X.over I g v).2.2 = 0 := h2 (by decide)
      rw [hz, map_zero, map_zero, mul_zero, map_zero]

end HodgeAtoms
