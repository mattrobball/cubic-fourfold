module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates_public.masterCocharacter
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- For a degeneration geometry of the master blowup, an integer `k : ℤ`, a master fixed
component `F` and an arbitrary `d : MasterCurveCoordinate N₁[X.over]`, if effective classes
`d0` and `d1` satisfy `coord d0 + coord d1 = d - (mk 0 0 0 (-k) + masterSectionClass F k)`,
then in the equivariant numerical curve group of the master blowup, the ordinary parts of
`d0` and `d1` together with the inverse coordinate class of `masterSectionClass F k` equal
`-masterCocharacterClass (-k) + coordinates.symm d`. This is the numerical class of the glued
map for `forwardSectionSupport`, and it is used for both weights. -/
@[blueprint "seidel_split_class"]
theorem seidelSplit_sectionClass (k : ℤ) (F : MasterFixedComponent) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let coord (e : D[X, I]) : MasterCurveCoordinate N₁[X.over] :=
      (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g e).val
    let coordinates : EquivariantNumericalCurveGroup (W[X, I]).over ≃+
        MasterCurveCoordinate N₁[X.over] :=
      masterCurveCoordinates X.over I r hr hcodim g
    let ordinary (e : D[X, I]) : EquivariantNumericalCurveGroup (W[X, I]).over :=
      coordinates.symm (coord e)
    ∀ (d : MasterCurveCoordinate N₁[X.over]) (d0 d1 : D[X, I]),
      coord d0 + coord d1 = d - (MasterCurveCoordinate.mk 0 0 0 (-k) + masterSectionClass F k) →
      ordinary d0 + ordinary d1 +
          coordinates.symm (masterSectionClass F k) =
        -masterCocharacterClass X I r hr hcodim g (-k) +
          coordinates.symm d := by
  intro coord coordinates ordinary d d0 d1 h
  show (coordinates.symm (coord d0) + coordinates.symm (coord d1)) +
      coordinates.symm (masterSectionClass F k) =
    -masterCocharacterClass X I r hr hcodim g (-k) + coordinates.symm d
  rw [← map_add, h, map_sub, map_add]
  have hm : coordinates.symm (MasterCurveCoordinate.mk 0 0 0 (-k)) =
      masterCocharacterClass X I r hr hcodim g (-k) :=
    (masterCocharacterClass_eq X I r hr hcodim g (-k)).symm
  rw [hm]
  abel

end HodgeAtoms
