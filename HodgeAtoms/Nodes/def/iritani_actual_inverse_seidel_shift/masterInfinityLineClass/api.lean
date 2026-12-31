module

public import HodgeAtoms.Nodes.«def».iritani_actual_inverse_seidel_shift
import all HodgeAtoms.Nodes.«def».iritani_actual_inverse_seidel_shift

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The chosen effective integral homology infinity-line class has equivariant curve lattice
coordinate `(0, ![1, 0, 0])`. -/
theorem masterInfinityLineClass_coord
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : IsProper (masterBlowup X.over I).hom :=
      show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
    (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1
      (masterBlowupCurveEquiv X.over I
        (integralToNumericalCurveClass (masterEquivariantTarget X I).over
          (masterInfinityLineClass X I r hr hcodim g))) =
        (0, ![1, 0, 0]) := by
  exact (masterInfinityLineClass_exists X I r hr hcodim g).choose_spec

end HodgeAtoms
