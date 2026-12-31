module
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.quotientEvaluation_coconeIso
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.rules.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.vertical.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.chartmap.api

public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option cleanup.letToHave false

/-- The chart of any identity evaluation cocone is vertically isomorphic to the
chart of any other one. -/
theorem markedChart_identity_vertical {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (q c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G)
      (stackActionQuotientSliceStack G X A).val).action)
    (hq : IsTorsorQuotientCoconeEvaluationId G X (stackActionQuotientSliceStack G X A) A q (𝟙 _))
    (hc : IsTorsorQuotientCoconeEvaluationId G X (stackActionQuotientSliceStack G X A) A c (𝟙 _))
    (J : A.action.Grothendieckᵒᵖ ⥤ (stackActionQuotientSliceStack G X A).val.CoGrothendieck)
    (hJ : J.rightOp ⋙ coGrothendieckReverseFunctor _ (stackActionQuotientSliceStack G X A).property.1 =
      Pseudofunctor.Grothendieck.map q ⋙ grothendieckPrecomp
        (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) _) :
    ∃ K : A.action.Grothendieckᵒᵖ ⥤ (stackActionQuotientSliceStack G X A).val.CoGrothendieck,
      K.rightOp ⋙ coGrothendieckReverseFunctor _ (stackActionQuotientSliceStack G X A).property.1 =
        Pseudofunctor.Grothendieck.map c ⋙ grothendieckPrecomp
          (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) _ ∧
      ∃ i : K ≅ J, ∀ x, ∃ h, (i.hom.app x).base = eqToHom h := by
  let Z := stackActionQuotientSliceStack G X A
  obtain ⟨K, hK, _⟩ := markedChart_identity G X A c hc
  obtain ⟨i⟩ := quotientEvaluation_coconeIso G (X := X) (A := A) q hq Z c (𝟙 _) hc
  obtain ⟨j, hj⟩ := markedChart_cocone_postcomp
    (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) q (𝟙 Z.val) c i
  have h := markedChart_vertical Z.property.1 Z.property.1 J K (𝟙 Z.val) _ _ hJ hK j
    (fun x => ⟨rfl, hj x⟩)
  rw [Pseudofunctor.CoGrothendieck.map_id_eq, Functor.comp_id] at h
  exact ⟨K, hK, h⟩

end HodgeAtoms.Stack
