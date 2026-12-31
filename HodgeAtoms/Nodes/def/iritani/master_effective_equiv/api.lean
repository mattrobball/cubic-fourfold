module

public import HodgeAtoms.Nodes.«def».iritani.master_effective_equiv
import all HodgeAtoms.Nodes.«def».iritani.master_effective_equiv

public section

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
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "Pline" =>
  Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))

/-- The master effective equivalence sends an effective curve class of the master blowup to the
lattice coordinates of its transport to the concrete blowup. -/
theorem masterEffectiveEquiv_val [hW : IsProper (masterBlowup X.over I).hom] (q : D[X, I]) :
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    (masterEffectiveEquiv X I r hr hcodim g q).val =
      (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1
        (masterBlowupCurveEquiv X.over I q.val) :=
  (rfl)

end HodgeAtoms
