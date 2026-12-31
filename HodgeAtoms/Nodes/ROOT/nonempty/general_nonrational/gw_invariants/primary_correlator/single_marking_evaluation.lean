module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The evaluation `ev_i : M_{0,n}(Y, β) ⟶ h_Y` at the single marking `i`, as a morphism of
stacks over `Spec ℂ`: the product evaluation `M_{0,n}(Y, β) ⟶ h_{Y^n}` followed by the morphism of
scheme stacks induced by the `i`-th coordinate projection `Y^n ⟶ Y`. -/
@[blueprint "single_marking_evaluation"]
def singleMarkingEvaluation (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) :
    StackOver.Hom (stableMapDMRealization Y n β)
      ⟨schemeStack Y.over.left, schemeStackMap Y.over.hom⟩ :=
  CategoryStruct.comp (obj := Over (schemeStack (Spec (CommRingCat.of ℂ))))
    (evaluationProductMorphism Y n β)
    (StackOver.Hom.mk'
      (𝒳 := ⟨schemeStack (schemePower Y.over n).left, schemeStackMap (schemePower Y.over n).hom⟩)
      (𝒴 := ⟨schemeStack Y.over.left, schemeStackMap Y.over.hom⟩)
      (schemeStackMap (WidePullback.π (fun _ : Fin n => Y.over.hom) i))
      (fun T x => by
        change (x.down.as ≫ WidePullback.π (fun _ : Fin n => Y.over.hom) i) ≫ Y.over.hom =
          x.down.as ≫ WidePullback.base (fun _ : Fin n => Y.over.hom)
        rw [Category.assoc, WidePullback.π_arrow]))

end HodgeAtoms
