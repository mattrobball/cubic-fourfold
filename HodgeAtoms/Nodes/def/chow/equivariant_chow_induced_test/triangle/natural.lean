module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecomp.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.quotientEvaluation_coconeIso
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.change.api

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Unit cocones evaluating to the identity give natural change of group. -/
theorem changeGroupMap_evaluation_naturality {S : Scheme.{u}} {G H : Grp (Over S)}
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (t : A.action ⟶ B.action)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) (stackActionQuotientSliceStack G X A).val).action)
    (d : B.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) (stackActionQuotientSliceStack G Y B).val).action)
    (hc : IsTorsorQuotientCoconeEvaluationId G X (stackActionQuotientSliceStack G X A) A c (𝟙 _))
    (hd : IsTorsorQuotientCoconeEvaluationId G Y (stackActionQuotientSliceStack G Y B) B d (𝟙 _)) :
    let a := A.restrictGroup (yonedaGrp.map ρ)
    let b := B.restrictGroup (yonedaGrp.map ρ)
    let r := CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A) (A' := B) t
    Nonempty (((stackActionQuotientChangeGroupMap G ρ X A c).left ≫
        (stackActionQuotientMap G X Y A B t).left :
        (stackActionQuotient H X a).X.toSchPseudofunctor ⟶
        (stackActionQuotient G Y B).X.toSchPseudofunctor) ≅
      (stackActionQuotientMap H X Y a b r).left ≫ (stackActionQuotientChangeGroupMap G ρ Y B d).left) := by
  apply changeGroupMap_intertwine ρ X Y A B t c d
  let f := stackActionQuotientSliceMap G X Y A B t
  have ht := IsTorsorQuotientCoconeEvaluationId.precomp_sliceMap G
    (X := X) (Y := Y) (A := A) (B := B) t hd
  obtain ⟨i⟩ := evaluationId_postcomp_self G c _ hc (t ≫ d) f _ ht (by
    rw [coGrothendieck_map_id_comp, Pseudofunctor.CoGrothendieck.map_comp_eq,
      Pseudofunctor.CoGrothendieck.map_id_eq, Functor.comp_id])
  exact ⟨i.symm⟩

end HodgeAtoms.Stack
