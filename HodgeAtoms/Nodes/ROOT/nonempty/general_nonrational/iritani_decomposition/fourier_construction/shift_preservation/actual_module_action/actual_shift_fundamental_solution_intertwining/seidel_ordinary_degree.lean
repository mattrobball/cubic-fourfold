module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap

/-- The cocharacter of a coordinate in the ordinary subgroup vanishes: membership in the
subgroup means that the third lattice entry is zero, and the cocharacter of the master curve
coordinate formed from a lattice vector is its last entry. -/
theorem masterOrdinaryCoordinateSubgroup_cocharacter {N : Type*} [AddCommGroup N]
    (v : masterOrdinaryCoordinateSubgroup N) :
    ((MasterCurveCoordinate.finAddEquiv N).symm v.val).cocharacter = 0 := by
  have hv : v.val.2 2 = 0 := by
    have h := AddMonoidHom.mem_ker.mp v.2
    rwa [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply] at h
  rw [MasterCurveCoordinate.finAddEquiv_symm_apply]
  exact hv

/-- The master-curve coordinate of an effective class has vanishing cocharacter: its ordinary
coordinate lies in the ordinary subgroup, whose elements have last lattice entry zero. -/
@[blueprint "HodgeAtoms.seidelEffectiveCoordinate_cocharacter"]
theorem seidelEffectiveCoordinate_cocharacter (q : D[X, I]) :
    ((MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
      (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val).cocharacter = 0 :=
  masterOrdinaryCoordinateSubgroup_cocharacter _

/-- The difference of the master-curve coordinates of two effective classes has vanishing
cocharacter: the difference of their ordinary coordinates lies in the ordinary subgroup, which is
closed under subtraction. -/
theorem seidelEffectiveCoordinate_cocharacter_sub (q q' : D[X, I]) :
    (((MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val) -
      ((MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q').val)).cocharacter = 0 := by
  have h := masterOrdinaryCoordinateSubgroup_cocharacter
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q -
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g q')
  rwa [AddSubgroup.coe_sub, map_sub] at h

end HodgeAtoms
