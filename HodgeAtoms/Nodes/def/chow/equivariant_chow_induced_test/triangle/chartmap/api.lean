module
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostcomp.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecomp.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.quotientEvaluation_coconeIso
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.evaluation_restrict
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.cocone.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.rules.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.vertical.api

public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "Q(" G "," X "," A ")" => stackActionQuotientSliceStack G X A
set_option quotPrecheck false in
local notation "Rev(" J "," Z ")" => (J).rightOp ⋙ coGrothendieckReverseFunctor (Z).val (Z).property.1
set_option quotPrecheck false in
local notation "Chart(" G "," c "," Z ")" => Pseudofunctor.Grothendieck.map c ⋙
  grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) (Z).val

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom]

/-- The split chart from the actual quotient unit lies strictly over the
scheme slice. It is full and faithful and covers all split torsors. -/
theorem markedChart_identity (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Q(G,X,A).val).action)
    (hc : IsTorsorQuotientCoconeEvaluationId G X Q(G,X,A) A c (𝟙 _)) :
    let P := stackActionQuotientSlicePresentation G X A
    ∃ J : A.action.Grothendieckᵒᵖ ⥤ Q(G,X,A).val.CoGrothendieck,
      Rev(J,Q(G,X,A)) = Chart(G,c,Q(G,X,A)) ∧
      J ⋙ Pseudofunctor.CoGrothendieck.forget P.1 =
        (Pseudofunctor.Grothendieck.forget A.action ⋙
          Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).op ⋙ unopUnop (Over S) ∧
      J.Full ∧ J.Faithful ∧
      ∀ t : P.1.CoGrothendieck, (∃ s : (P.2.val.functor.obj t).base.base ⟶
        ((torsorTotalSpace G).obj (P.2.val.functor.obj t).base).X,
        s ≫ (P.2.val.functor.obj t).base.fiber.π = 𝟙 _) → J.essImage t := by
  intro P
  obtain ⟨J, hJ, rest⟩ := markedChart_cocone_iso G (X := X) (Z := Q(G,X,A)) (A := A)
    P.2.val (fun t => Functor.congr_obj P.2.property t) c (evalPostPred_of_evaluationId G hc)
  refine ⟨J, hJ, ?_, rest⟩
  exact congrArg (fun F => (F ⋙ Pseudofunctor.Grothendieck.forget P.1).leftOp) hJ

/-- On compatible split charts the slice quotient map is given by the
original equivariant morphism on the labelled action categories. -/
theorem markedChart_quotient_map (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (t : A.action ⟶ B.action)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Q(G,X,A).val).action)
    (d : B.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Q(G,Y,B).val).action)
    (hc : IsTorsorQuotientCoconeEvaluationId G X Q(G,X,A) A c (𝟙 _))
    (hd : IsTorsorQuotientCoconeEvaluationId G Y Q(G,Y,B) B d (𝟙 _))
    (J : A.action.Grothendieckᵒᵖ ⥤ Q(G,X,A).val.CoGrothendieck)
    (K : B.action.Grothendieckᵒᵖ ⥤ Q(G,Y,B).val.CoGrothendieck)
    (hJ : Rev(J,Q(G,X,A)) = Chart(G,c,Q(G,X,A)))
    (hK : Rev(K,Q(G,Y,B)) = Chart(G,d,Q(G,Y,B))) :
    ∃ j : (Pseudofunctor.Grothendieck.map t).op ⋙ K ≅
        J ⋙ Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G X Y A B t),
      ∀ x, ∃ h, (j.hom.app x).base = eqToHom h := by
  let f := stackActionQuotientSliceMap G X Y A B t
  have ht := IsTorsorQuotientCoconeEvaluationId.precomp_sliceMap G
    (X := X) (Y := Y) (A := A) (B := B) t hd
  obtain ⟨i⟩ := evaluationId_postcomp_self G c _ hc (t ≫ d) f _ ht (by
    rw [coGrothendieck_map_id_comp, Pseudofunctor.CoGrothendieck.map_comp_eq,
      Pseudofunctor.CoGrothendieck.map_id_eq, Functor.comp_id])
  obtain ⟨j, hj⟩ := markedChart_cocone_postcomp
    (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) c f (t ≫ d) i
  refine markedChart_vertical Q(G,X,A).property.1 Q(G,Y,B).property.1 J ((Pseudofunctor.Grothendieck.map t).op ⋙ K)
    f _ _ hJ ?_ j (fun x => ⟨rfl, hj x⟩)
  rw [Pseudofunctor.Grothendieck.map_comp_eq, Functor.assoc]
  exact congrArg (Pseudofunctor.Grothendieck.map t ⋙ ·) hK

/-- On compatible split charts the actual change of group has the vertical
identification given by applying the homomorphism to each label. -/
theorem markedChart_change {H : Grp (Over S)}
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Q(G,X,A).val).action) :
    let R := A.restrictGroup (yonedaGrp.map ρ)
    let g := Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat))
    ∀ (d : R.action ⟶ (trivialCoherentAction (yonedaGrp.obj H) Q(H,X,R).val).action),
    IsTorsorQuotientCoconeEvaluationId H X Q(H,X,R) R d (𝟙 _) →
    ∀ (J : R.action.Grothendieckᵒᵖ ⥤ Q(H,X,R).val.CoGrothendieck)
      (K : A.action.Grothendieckᵒᵖ ⥤ Q(G,X,A).val.CoGrothendieck),
    Rev(J,Q(H,X,R)) = Chart(H,d,Q(H,X,R)) →
    Rev(K,Q(G,X,A)) = Chart(G,c,Q(G,X,A)) →
    ∃ j : (grothendieckPrecomp g A.action).op ⋙ K ≅
        J ⋙ Pseudofunctor.CoGrothendieck.map (torsorQuotientCoconeDescentMap ρ X Q(G,X,A) A c),
      ∀ x, ∃ h, (j.hom.app x).base = eqToHom h := by
  intro R g d hd J K hJ hK
  let f := torsorQuotientCoconeDescentMap ρ X Q(G,X,A) A c
  have hf := (IsTorsorQuotientCoconeEvaluation.iff_restrictGroup ρ X Q(G,X,A) A c f).mp
    (stackActionQuotientChangeGroupMap_isEvaluation G ρ X A c)
  obtain ⟨i⟩ := quotientEvaluation_coconeIso H (X := X) (A := R) d hd Q(G,X,A) _ f hf
  obtain ⟨j, hj⟩ := markedChart_cocone_postcomp
    (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))) d f _ i
  refine markedChart_vertical Q(H,X,R).property.1 Q(G,X,A).property.1 J ((grothendieckPrecomp g A.action).op ⋙ K)
    f _ _ hJ ?_ j (fun x => ⟨rfl, hj x⟩)
  exact (congrArg (grothendieckPrecomp g A.action ⋙ ·) hK).trans
    (markedChart_cocone_restrict ρ X Q(G,X,A) A c).symm

end HodgeAtoms.Stack
