module

public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.degree

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The lattice degree of the curve coordinate of an effective class of the master space is its
Novikov degree. -/
theorem masterCurveCoordinate_degree_eq (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData) [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    [hW : IsProper (masterBlowup X.over I).hom]
    (d : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) :
    (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.2.2
        ((equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1
          (masterBlowupCurveEquiv X.over I d.val)) =
      novikovCurveDegree (masterEquivariantTarget X I) d := by
  rw [masterEffectiveOrdinaryCoordinate_degree X I r hr hcodim g d,
    masterEffectiveOrdinaryCoordinate_val]

end HodgeAtoms
