module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections
import all HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

/-- The base projection of `geometricBorelEvaluationProjections` applies `eB` to the map to `B`. -/
theorem geometricBorelEvaluationProjections_fst_apply
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y]
    (s n : ℕ) (B : Over (Spec (CommRingCat.of ℂ))) (X : Over B.left)
    (eB : ComplexPoint B ≃ₜ borelApproximation PUnit s)
    (eX : ComplexPoint ((Over.map B.hom).obj X) ≃ₜ borelApproximation Y s)
    (x : ComplexPoint ((Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => X)))) :
    (geometricBorelEvaluationProjections s n B X eB eX).1 x =
      eB (Point.map (Over.homMk (∏ᶜ (fun _ : Fin n => X)).hom rfl :
        (Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => X)) ⟶ B) x) := by
  rfl

/-- The `i`-th marked projection of `geometricBorelEvaluationProjections` applies `eX` to the `i`-th
product projection. -/
theorem geometricBorelEvaluationProjections_snd_apply
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y]
    (s n : ℕ) (B : Over (Spec (CommRingCat.of ℂ))) (X : Over B.left)
    (eB : ComplexPoint B ≃ₜ borelApproximation PUnit s)
    (eX : ComplexPoint ((Over.map B.hom).obj X) ≃ₜ borelApproximation Y s)
    (i : Fin n) (x : ComplexPoint ((Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => X)))) :
    (geometricBorelEvaluationProjections s n B X eB eX).2 i x =
      eX (Point.map ((Over.map B.hom).map (Pi.π (fun _ : Fin n => X) i)) x) := by
  rfl

end HodgeAtoms
