module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_completion
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target.novikov_public.masterNovikovEnergy_nonneg
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child2_public.seidelAmbientInverseTransport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv.api
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Data.Sigma.Interval
public import Mathlib.Data.ZMod.Units
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The effective integral homology curve classes of the master blowup as equivariant
numerical curve classes: the ordinary equivariant curve class map of the master target,
whose master-data coordinates are those of the class and whose cocharacter coordinate
is zero. -/
def masterOrdinaryCurveClass :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over) →+
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over :=
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  ordinaryEquivariantCurveClass (masterEquivariantTarget X I).over

/-- The cocharacter coordinate of an equivariant curve class of the master blowup,
as an additive homomorphism: the last master curve coordinate. -/
def masterCocharacterHom :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over →+ ℤ :=
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  { toFun := fun β => masterCocharacter (masterCurveCoordinates X.over I r hr hcodim g β)
    map_zero' := by
      show masterCocharacter (masterCurveCoordinates X.over I r hr hcodim g (0)) = 0
      rw [show masterCurveCoordinates X.over I r hr hcodim g (0) = 0 from map_zero _,
        MasterCurveCoordinate.zero_eq_mk]
      exact masterCocharacter_mk 0 0 0 0
    map_add' := by
      intro a b
      have hadd : masterCurveCoordinates X.over I r hr hcodim g (a + b)
          = masterCurveCoordinates X.over I r hr hcodim g a
            + masterCurveCoordinates X.over I r hr hcodim g b := map_add _ _ _
      rw [hadd, masterCocharacter_add] }

/-- The cast of the cocharacter coordinate of a master blowup class to `ℂ` is its
general weight-one pairing value. -/
theorem masterCocharacterHom_cast_eq
    (gam : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ((masterCocharacterHom X I r hr hcodim g gam : ℤ) : ℂ)
      = equivariantWeightOnePairing (masterEquivariantTarget X I).over gam := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  rw [show equivariantWeightOnePairing (masterEquivariantTarget X I).over gam
      = weightOnePairing g gam from
    congrFun (congrArg DFunLike.coe (equivariantWeightOnePairing_eq_weightOnePairing g)) gam]
  have hprod := congrFun (masterCurveCoordinates_prod X.over I r hr hcodim g) gam
  have hcoord : masterCocharacter (masterCurveCoordinates X.over I r hr hcodim g gam)
      = (Classical.choose (master_curve_coordinate_equiv X.over I r hr hcodim g) gam).2.2.2 := by
    have h2 : (MasterCurveCoordinate.prodAddEquiv _
        (masterCurveCoordinates X.over I r hr hcodim g gam)).2.2.2
        = (Classical.choose (master_curve_coordinate_equiv X.over I r hr hcodim g) gam).2.2.2 :=
      congrArg (fun p => p.2.2.2) hprod
    rw [MasterCurveCoordinate.prodAddEquiv_apply] at h2
    exact h2
  show ((masterCocharacter (masterCurveCoordinates X.over I r hr hcodim g gam) : ℤ) : ℂ) = _
  rw [hcoord]
  exact (Classical.choose_spec (master_curve_coordinate_equiv X.over I r hr hcodim g)).1 gam

/-- The master ordinary curve class map is the general ordinary equivariant curve
class map of the master target: both send an effective class to the equivariant
class with the same master coordinates and cocharacter zero. -/
theorem masterOrdinaryCurveClass_eq_ordinaryEquivariantCurveClass :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    masterOrdinaryCurveClass X I g
      = ordinaryEquivariantCurveClass (masterEquivariantTarget X I).over := by
  rfl

end HodgeAtoms
