module

public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.«def».iritani.givental_shift_relative_offsets
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component_public.MasterGeometricSectionData
import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component_public.MasterGeometricSectionData.api

@[expose] public section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped AlgebraicGeometry

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "vec(" a ")" => (MasterCurveCoordinate.finAddEquiv _ (a))


/-- The absolute section offsets have zero cocharacter, and the three exponents after
factoring out the maximal-section monomial belong to the actual effective curve monoid. -/
@[blueprint "givental_shift_relative_offsets"]
theorem giventalShift_relativeOffsets
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (β : MasterCurveCoordinate N₁[X]) :
    let b := masterCocharacter β
    let sections := masterSectionAndMaximalComponent X I r hr hcodim g (-b)
    let δX := β + sections.sigmaX
    let δZ := β + sections.sigmaZ
    let δXt := β + sections.sigmaXt
    let δmax := β + sections.sigmaMax
    let QW := (equivariantCurveLattice ℂ X I r hr hcodim _ g).2.1.1
    masterCocharacter δX = 0 ∧ masterCocharacter δZ = 0 ∧
      masterCocharacter δXt = 0 ∧ masterCocharacter δmax = 0 ∧
      vec(δX - δmax) ∈ QW ∧ vec(δZ - δmax) ∈ QW ∧ vec(δXt - δmax) ∈ QW := by
  let b := masterCocharacter β
  have hsections := masterSectionAndMaximalComponent_formulas X I r hr hcodim g (-b)
  obtain ⟨hX, hZ, hXt, hmax, _, _, _⟩ := hsections
  let QW := (equivariantCurveLattice ℂ X I r hr hcodim _ g).2.1.1
  have hgen := blowupFiberClasses_mem_qW ℂ X I r hr hcodim _ g
  have heffective := giventalShift_relativeOffsets_of_fibres QW hgen.1 hgen.2 b
  dsimp only
  rw [hX, hZ, hXt, hmax]
  simp only [neg_neg, add_sub_add_left_eq_sub]
  have hb : masterCocharacter β = b := rfl
  have subVec (x y x' y' m : ℤ) :
      ((0 : N₁[X]), ![x, y, m]) - (0, ![x', y', m]) = (0, ![x - x', y - y', 0]) := by
    refine Prod.ext (sub_self _) ?_
    funext i
    fin_cases i <;> simp
  simp only [masterCocharacter_add, masterCocharacter_mk, hb, add_neg_cancel, true_and,
    map_sub, MasterCurveCoordinate.finAddEquiv_apply, subVec, sub_self, zero_sub, sub_zero]
  exact heffective

end HodgeAtoms
