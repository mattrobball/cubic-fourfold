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
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_arrows.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_identity.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_vertical
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostcomp.api

import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecomp.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.evaluation_restrict
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_change
public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option cleanup.letToHave false

attribute [local irreducible] stackActionQuotientSlicePresentation

/-- Chart arrows for an evaluation along a homomorphism of acting groups. -/
theorem markedChart_restrict_arrows {S : Scheme.{u}} {G H : Grp (Over S)}
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X Z : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : (stackActionQuotientSlicePresentation H X (A.restrictGroup (yonedaGrp.map ρ))).1 ⟶ Z.val)
    (hd : IsTorsorQuotientCoconeEvaluation ρ X Z A c d)
    (K : A.action.Grothendieckᵒᵖ ⥤ Z.val.CoGrothendieck)
    (hK : K.rightOp ⋙ coGrothendieckReverseFunctor Z.val Z.property.1 =
      Pseudofunctor.Grothendieck.map c ⋙ grothendieckPrecomp
        (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z.val)
    {E : Type*} [Category E] (p : E ⥤ Over S)
    (W : Z.val.CoGrothendieck ⥤ E) (hW : W ⋙ p = Pseudofunctor.CoGrothendieck.forget Z.val)
    (Φ : A.action.Grothendieckᵒᵖ ⥤ E) (i : K ⋙ W ≅ Φ)
    (hi : ∀ x, ∃ h, p.map (i.hom.app x) = eqToHom h) :
    let R := A.restrictGroup (yonedaGrp.map ρ)
    let g := Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat))
    let B : R.action.Grothendieck ⥤ A.action.Grothendieck := grothendieckPrecomp g A.action
    let P := stackActionQuotientSlicePresentation H X R
    HasMarkedChartArrows H (X := X) R P.1 P.2.val.functor p (B.op ⋙ Φ)
      (Pseudofunctor.CoGrothendieck.map d ⋙ W) := by
  intro R g B P
  have hf := (IsTorsorQuotientCoconeEvaluation.iff_restrictGroup ρ X Z A c d).mp hd
  have ev := evalPostPred_of_evaluationId H hf
  dsimp only at ev
  have hv := (congrArg (grothendieckPrecomp g A.action ⋙ ·) hK).trans
    (markedChart_cocone_restrict ρ X Z A c).symm
  exact evalPostPred_transport_chart H (X := X) (Z := Z) R P.1 P.2.val.functor
    (fun t => Functor.congr_obj P.2.property t) _ d ev B K hv p W hW Φ i hi

/-- The marked evaluation arrows for the quotient obtained by changing groups. -/
theorem markedChart_change_arrows {S : Scheme.{u}} {G H : Grp (Over S)}
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) (stackActionQuotientSliceStack G X A).val).action)
    (hc : IsTorsorQuotientCoconeEvaluationId G X (stackActionQuotientSliceStack G X A) A c (𝟙 _))
    (Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A)
    (b : ∀ (y : StackActionQuotientTotal G A)
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        Φ.obj (op (y.fiber.val.obj k)) ⟶ y)
    (hproj : Φ ⋙ stackActionQuotientProjection G A =
        (Pseudofunctor.Grothendieck.forget A.action ⋙
          Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).op ⋙ unopUnop (Over S))
    (hb_base : ∀ y k, HEq (b y k).base.base (k.fiber.down.as ≫ y.base.fiber.π))
    (hnat_label : ∀ y {k k' : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)} (a : k ⟶ k'),
        Φ.map (y.fiber.val.map a).op ≫ b y k = b y k')
    (hnat_morph : ∀ {y y' : StackActionQuotientTotal G A} (m : y ⟶ y')
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        Φ.map (totalFiberApp G m k).op ≫ b y k ≫ m =
          b y' ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj k)) :
    let R := A.restrictGroup (yonedaGrp.map ρ)
    let g := Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat))
    let B : R.action.Grothendieck ⥤ A.action.Grothendieck := grothendieckPrecomp g A.action
    let P := stackActionQuotientSlicePresentation H X R
    let F := P.2.val.functor
    let d := torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack G X A) A c
    let W := Pseudofunctor.CoGrothendieck.map d ⋙ (stackActionQuotientSlicePresentation G X A).2.val.functor
    HasMarkedChartArrows H (X := X) R P.1 F (stackActionQuotientProjection G A) (B.op ⋙ Φ) W := by
  obtain ⟨K, k, hK, hk⟩ := markedChart_realize G X A c hc Φ b hproj hb_base hnat_label hnat_morph
  exact markedChart_restrict_arrows ρ X (stackActionQuotientSliceStack G X A) A c _
    (stackActionQuotientChangeGroupMap_isEvaluation G ρ X A c) K hK (stackActionQuotientProjection G A)
    (stackActionQuotientSlicePresentation G X A).2.val.functor
    (stackActionQuotientSlicePresentation G X A).2.property Φ k hk

end HodgeAtoms.Stack
