module

public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift
import all HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The defining value of `masterCocharacterClass m`: the inverse coordinate isomorphism
applied to the cocharacter coordinate tuple `(0, 0, 0, m)`. -/
theorem masterCocharacterClass_eq (m : ℤ) :
    masterCocharacterClass X I r hr hcodim g m =
      (masterCurveCoordinates X.over I r hr hcodim g).symm
        (MasterCurveCoordinate.mk 0 0 0 m) := by
  rfl

end HodgeAtoms
