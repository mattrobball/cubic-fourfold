module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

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

/-- The ordinary lattice coordinate of an effective numerical curve class of the
master blowup: restrict `masterCurveCoordinates` to the image of the ordinary
class under the zero-cocharacter inclusion into the equivariant numerical group,
packaged in the ordinary subgroup (last coordinate zero). -/
@[blueprint "master_effective_ordinary_coordinate"]
def masterEffectiveOrdinaryCoordinate (q : D[X, I]) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : IsProper (masterBlowup X.over I).hom :=
    show IsProper (W[X, I]).structureMap from inferInstance
  let v := (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1
    (masterBlowupCurveEquiv X.over I q.val)
  let incl : EquivariantNumericalCurveGroup (W[X, I]).over :=
    (masterCurveCoordinates X.over I r hr hcodim g).symm
      (masterOrdinaryInclusion v.1 (v.2 0) (v.2 1))
  have hcoord : masterCurveCoordinates X.over I r hr hcodim g incl =
      masterOrdinaryInclusion v.1 (v.2 0) (v.2 1) :=
    AddEquiv.apply_symm_apply _ _
  exact (⟨MasterCurveCoordinate.finAddEquiv _
      (masterCurveCoordinates X.over I r hr hcodim g incl), by
    change (MasterCurveCoordinate.finAddEquiv _
      (masterCurveCoordinates X.over I r hr hcodim g incl)).2 2 = 0
    rw [MasterCurveCoordinate.finAddEquiv_apply, hcoord]
    exact masterOrdinary_cocharacter v.1 (v.2 0) (v.2 1)⟩ :
    masterOrdinaryCoordinateSubgroup _)

end HodgeAtoms
