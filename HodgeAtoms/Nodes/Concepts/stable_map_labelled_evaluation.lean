module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.discreteCat
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_assembly

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The marked evaluation on every test family determines the equivariant
map to the discrete pseudofunctor of the target with its scheme action. -/
@[blueprint "stable_map_labelled_evaluation"]
theorem stableMapLabelledEvaluation (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) :
    let S := Spec (CommRingCat.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let X := (degreeStableMapProperty Y n β).fullsubcategory
    let A := degreeStableMapCoherentAction Y T hT n β
    let D := (schemeActionPoints T Y.over ⋙ discreteCat.{0, 1}).toPseudofunctor'
    let J := (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor
    ∃! ev : A.action ⟶ D, ∀ (U : Over S) (x : X.obj ⟨op U⟩),
      let u : LocallyDiscrete (Over S)ᵒᵖ := ⟨op U⟩
      let e := congrArg (fun P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1} => P.obj u)
        A.restrict.symm
      let ξ := (eqToHom e).toFunctor.obj x
      ((ev.app (J.obj u)).toFunctor.obj ξ).down.as = degreeEvaluationOver Y n β U i x := by
  exact labelledEvaluation_degree Y T hT n β i

end HodgeAtoms
