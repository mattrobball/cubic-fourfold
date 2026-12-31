module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_equiv
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.BlowupCoefficientRings
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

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
  (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The Novikov degree of an effective class is the lattice degree of its ordinary
coordinate. -/
theorem masterEffectiveOrdinaryCoordinate_degree (q : D[X, I]) :
    novikovCurveDegree (W[X, I]) q = (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.2.2
      (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val := by
  haveI : IsProper (masterBlowup X.over I).hom :=
    inferInstanceAs (IsProper (masterEquivariantTarget X I).structureMap)
  rw [← masterEffectiveEquiv_degree X I r hr hcodim g q,
    ← masterEffectiveEquiv_toOrdinary X I r hr hcodim g q, masterEffectiveToOrdinary_val]

/-- If the ordinary coordinates of two effective classes differ by `t`, their Novikov degrees
differ by the lattice degree of `t`. -/
theorem masterEffectiveOrdinaryCoordinate_degree_add (q q' : D[X, I])
    (t : masterOrdinaryCoordinateSubgroup N₁[X.over])
    (h : masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' =
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g q + t) :
    novikovCurveDegree (W[X, I]) q' = novikovCurveDegree (W[X, I]) q +
      (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.2.2 t.val := by
  rw [masterEffectiveOrdinaryCoordinate_degree X I r hr hcodim g q',
    masterEffectiveOrdinaryCoordinate_degree X I r hr hcodim g q, h]
  exact map_add _ _ _

end HodgeAtoms
