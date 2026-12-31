module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximation
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Triangulated.Functor

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

/-- The analytic base and insertion projections of the relative evaluation product. -/
@[blueprint "geometric_borel_evaluation_projections"]
def geometricBorelEvaluationProjections
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y]
    (s n : ℕ) (B : Over (Spec (CommRingCat.of ℂ))) (X : Over B.left)
    (eB : ComplexPoint B ≃ₜ borelApproximation PUnit s)
    (eX : ComplexPoint ((Over.map B.hom).obj X) ≃ₜ borelApproximation Y s) :
    let P := ∏ᶜ (fun _ : Fin n => X)
    let Z := TopCat.of (ComplexPoint ((Over.map B.hom).obj P))
    (Z ⟶ borelApproximation PUnit s) × (Fin n → (Z ⟶ borelApproximation Y s)) :=
  let P := ∏ᶜ (fun _ : Fin n => X)
  let p : (Over.map B.hom).obj P ⟶ B := Over.homMk P.hom rfl
  (TopCat.ofHom ⟨fun x => eB (Point.map p x),
      eB.continuous.comp (Point.continuous_map p)⟩,
    fun i =>
      let pr := (Over.map B.hom).map (Pi.π (fun _ : Fin n => X) i)
      TopCat.ofHom ⟨fun x => eX (Point.map pr x),
        eX.continuous.comp (Point.continuous_map pr)⟩)

end HodgeAtoms
