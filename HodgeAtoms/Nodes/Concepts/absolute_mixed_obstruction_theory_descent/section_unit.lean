module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.torsor_total_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_section_stack_map
public import HodgeAtoms.Nodes.Concepts.coherent_action_unit_labelled_diagram
public import HodgeAtoms.Nodes.Concepts.pointed_quotient_evaluation_functor
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_slice_map

import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.unit_comparison
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.eval_mark.diagram

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local irreducible] stackActionQuotientSlicePresentation actionQuotientUnderlyingTestMarking
  pointedQuotientEvaluationFunctor coherentActionUnitLabelledDiagram

/-- On the principal cover a section identifies the given diagram of
equivariant maps with the marked unit on its diagram of evaluations. -/
theorem pointedQuotientSectionUnitIso {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (X : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))) X.val) :
    let S := Spec (CommRingCat.of k)
    let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))
    let P := stackActionQuotientSlicePresentation G X A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G X A
    let c := map (a.toQuotient q).left
    let f : StackInGroupoids.Hom (a.principalCover q).X (a.mixed q).X := (a.principalProjection q).left
    let z := map f
    let W : _ ⥤ StackActionQuotientTotal G A := c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let F := Pseudofunctor.CoGrothendieck.forget _
    let R := W ⋙ F
    let B := Pseudofunctor.CoGrothendieck.forget H
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let χ := Functor.isoWhiskerLeft (z ⋙ c) (actionQuotientUnderlyingTestMarking G X A).val
    let Y := z ⋙ W
    let T := (z ⋙ R) ⋙ B
    ∀ s : T ⟶ (z ⋙ R) ⋙ E,
      let e := pointedQuotientEvaluationFunctor G A X.property.1 Y s
      let d := coherentActionUnitLabelledDiagram A X.property.1 T e.val e.property.1
      let j := (stackActionQuotient_unit_marked_exists G X A).choose
      s ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection G) = 𝟙 _ →
        Nonempty (d.val ⋙ map j ⋙ P.2.val.functor ≅ Y) := by
  intro S G P H q c f z W F R B E χ Y T s e d j hs
  exact sectionUnitIso_of_chart G X A (markedSectionDiagramIso G A X.property.1) Y s hs

end HodgeAtoms.Stack
