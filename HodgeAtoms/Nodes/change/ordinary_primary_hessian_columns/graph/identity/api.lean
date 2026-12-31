module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections

public noncomputable section

open CategoryTheory Opposite Bicategory Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

theorem universalSections_identity_graph
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let S : Scheme.{0} := Spec (.of ℂ)
    let _abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let q := degreeForgetfulMorphism Y n β
    let piUniv :=
      Pseudofunctor.StrongTrans.vcomp
        (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S))
        (markedCurveStackLiftToFamilies n S)
    ∀ j T (ξ : ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj T),
    let x := ((universalSections Y n β j).app T).toFunctor.obj ξ
    x.fst = ξ ∧ HEq x.iso.hom (𝟙 ((q.app T).toFunctor.obj x.fst)) ∧
      (piUniv.app T).toFunctor.obj x.snd = (q.app T).toFunctor.obj x.fst := by
  let := degreeStableMapProperty_isClosed Y n β
  intro S abs q piUniv j T ξ x
  exact ⟨rfl, HEq.rfl, rfl⟩

end HodgeAtoms.Stack
