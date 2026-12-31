module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_ordinary_power
import all HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory HodgeAtoms.Stack

namespace HodgeAtoms

/-- Choosing a single geometric degree suffices to realize all projections
on the common stage target. -/
theorem verticalStagePower {C : Type*} {n a b : ℕ} {Y B : TopCat}
    (A : FiniteBorelDescendantStage C n a b Y B) (x : C)
    (V : SmoothProjectiveComplexVariety) (e : ComplexPoint V.over ≃ₜ Y)
    (h : let R := A.reindex (fun _ : PUnit.{1} => x)
         ∃ f : R.P ⟶ schemePower V.over n, ∀ i,
          (complexAnalytification.map f ≫ schemePowerProjTop V.over n i) ≫
            TopCat.ofHom e.toContinuousMap = R.pr i) :
    ∃ f : A.P ⟶ schemePower V.over n, ∀ i,
      (complexAnalytification.map f ≫ schemePowerProjTop V.over n i) ≫
        TopCat.ofHom e.toContinuousMap = A.pr i := h

end HodgeAtoms
