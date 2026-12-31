module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.label_bijective_of_full
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.reverse.full.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.chartmap.api
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel

/-!
# Arrows of a quotient between images of points of the atlas
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option autoImplicit false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Drop(" G ")" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor
local notation "One(" G ")" => (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
local notation "Quo(" G ", " X ", " A ")" => (stackActionQuotientSlicePresentation G X A).1
local notation "IdEval(" G ", " X ", " A "; " q ")" =>
  IsTorsorQuotientCoconeEvaluationId G X ⟨(stackActionQuotientSlicePresentation G X A).1,
    stackActionQuotient_isStack G X A _ _ (stackActionQuotientSlicePresentation G X A).2.property⟩ A q (𝟙 _)

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom]

/-- Let `q` be the quotient map of an action of `G` on `X`, given by a transformation which satisfies the
evaluation identity of the torsor presentation. For points `x` and `y` of `X` over `U`, the arrows from
`q x` to `q y` are the images of the pairs of a point `g` of `G` and an arrow from `x` to `g y`, each of
exactly one pair. -/
theorem quotientEvaluation_labelledArrow_bijective (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (q : A.action ⟶ Drop(G).comp Quo(G, X, A)) (hq : IdEval(G, X, A; q)) (U : Over S)
    (x y : A.action.obj ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)⟩) :
    Function.Bijective (fun v : Σ g : (yonedaGrp.obj G).obj (op U),
        x ⟶ (A.action.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj y =>
      (show (q.app ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)⟩).toFunctor.obj x ⟶
          (q.app ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)⟩).toFunctor.obj y from
        (q.app ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)⟩).toFunctor.map v.2 ≫
          (q.naturality (singleObjSectionLabel (op U) v.1).toLoc).hom.toNatTrans.app y ≫
            (Quo(G, X, A).mapId ⟨op U⟩).hom.toNatTrans.app
              ((q.app ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)⟩).toFunctor.obj y))) := by
  let Z : FppfSliceStack S := stackActionQuotientSliceStack G X A
  obtain ⟨J, hJ, -, full, faithful, -⟩ := markedChart_identity G X A q hq
  have h₁ := coGrothendieckReverseFunctor_full Z.val Z.property.1
  have h₂ := coGrothendieckReverseFunctor_faithful Z.val Z.property.1
  refine label_bijective_of_fullyFaithful (K := Quo(G, X, A)) q ?_ ?_ U
    (action_fiber_isGroupoid A X.property.1 _) (Z.property.1 (op U)) x y
  · exact hJ ▸ (inferInstance :
      (J.rightOp ⋙ coGrothendieckReverseFunctor Z.val Z.property.1).Full)
  · exact hJ ▸ (inferInstance :
      (J.rightOp ⋙ coGrothendieckReverseFunctor Z.val Z.property.1).Faithful)

end HodgeAtoms.Stack
