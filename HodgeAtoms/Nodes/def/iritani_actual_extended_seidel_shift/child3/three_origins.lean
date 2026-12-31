module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.master_ordinary_torsion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_ordinary_degree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open scoped Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- For every integer `k`, the master curve coordinates `(0, -k, 0, k)`, `(0, 0, -k, k)` and
`(0, 0, 0, k)` give a three-element set of origins of cocharacter `k`, while the cocharacter
vanishes on every ordinary class; when `k = 0` the set is `{0}`. -/
theorem masterSeidel_three_origins (k : ℤ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let coords : EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over ≃+
        MasterCurveCoordinate _ := masterCurveCoordinates X.over I r hr hcodim g
    let χ := masterCocharacterHom X I r hr hcodim g
    let ord := masterOrdinaryCurveClass X I g
    let B : Finset (EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over) :=
      {coords.symm (MasterCurveCoordinate.mk 0 (-k) 0 k),
       coords.symm (MasterCurveCoordinate.mk 0 0 (-k) k),
       coords.symm (MasterCurveCoordinate.mk 0 0 0 k)}
    (∀ d, χ (ord d) = 0) ∧
      (∀ b ∈ B, χ b = k) ∧ (k = 0 → B = {0}) := by
  classical
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  let coords : EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over ≃+
      MasterCurveCoordinate _ := masterCurveCoordinates X.over I r hr hcodim g
  refine ⟨?_, ?_, ?_⟩
  · intro d
    rw [masterCocharacterHom_apply X I r hr hcodim g
      (masterOrdinaryCurveClass X I g d)]
    rw [masterOrdinaryCurveClass_coords X I r hr hcodim g d]
    exact seidelEffectiveCoordinate_cocharacter X I r hr hcodim g
      ⟨integralToNumericalCurveClass (masterEquivariantTarget X I).over d,
        integralToNumericalCurveClass_mem_effective (masterEquivariantTarget X I).over d⟩
  · intro b hb
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with h | h | h
    · rw [h]
      rw [masterCocharacterHom_apply X I r hr hcodim g]
      change masterCocharacter
        (coords (coords.symm (MasterCurveCoordinate.mk 0 (-k) 0 k))) = k
      exact (congrArg masterCocharacter
        (AddEquiv.apply_symm_apply coords (MasterCurveCoordinate.mk 0 (-k) 0 k))).trans
        (masterCocharacter_mk 0 (-k) 0 k)
    · rw [h]
      rw [masterCocharacterHom_apply X I r hr hcodim g]
      change masterCocharacter
        (coords (coords.symm (MasterCurveCoordinate.mk 0 0 (-k) k))) = k
      exact (congrArg masterCocharacter
        (AddEquiv.apply_symm_apply coords (MasterCurveCoordinate.mk 0 0 (-k) k))).trans
        (masterCocharacter_mk 0 0 (-k) k)
    · rw [h]
      rw [masterCocharacterHom_apply X I r hr hcodim g]
      change masterCocharacter
        (coords (coords.symm (MasterCurveCoordinate.mk 0 0 0 k))) = k
      exact (congrArg masterCocharacter
        (AddEquiv.apply_symm_apply coords (MasterCurveCoordinate.mk 0 0 0 k))).trans
        (masterCocharacter_mk 0 0 0 k)
  · intro hk
    rw [hk]
    have hsymm0 :
        coords.symm (MasterCurveCoordinate.mk 0 0 0 0) = 0 := by
      rw [← MasterCurveCoordinate.zero_eq_mk]
      exact AddEquiv.map_zero _
    apply Finset.ext
    intro x
    change x ∈ ({coords.symm (MasterCurveCoordinate.mk 0 0 0 0),
                 coords.symm (MasterCurveCoordinate.mk 0 0 0 0),
                 coords.symm (MasterCurveCoordinate.mk 0 0 0 0)} :
                   Finset (EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over)) ↔
      x ∈ ({0} : Finset (EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over))
    simp only [Finset.mem_insert, Finset.mem_singleton, hsymm0]
    constructor
    · intro h
      rcases h with h | h | h <;> exact h
    · intro h
      exact Or.inl h

end HodgeAtoms
