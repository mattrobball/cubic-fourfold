module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecomp.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostcomp.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api

import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.quotientSection

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] {X Y : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val}

/-- A vertical isomorphism between the two composites on total categories
gives a commutative square after extension from the slice. -/
theorem ofSliceMap_square_of_total {P Q R T : FppfSliceStack S}
    (a : P.val ⟶ Q.val) (b : Q.val ⟶ T.val) (c : P.val ⟶ R.val) (d : R.val ⟶ T.val)
    (e : Pseudofunctor.CoGrothendieck.map (a ≫ b) ≅ Pseudofunctor.CoGrothendieck.map (c ≫ d))
    (he : ∀ x, (Pseudofunctor.CoGrothendieck.forget T.val).map (e.hom.app x) = 𝟙 x.base) :
    Nonempty (@CategoryTheory.Iso
      ((OnBase P).X.toSchPseudofunctor ⟶ (OnBase T).X.toSchPseudofunctor) _
      (((StackOver.ofSliceMap P.property.1 Q.property.1 P.property.2 Q.property.2 a).left :
        (OnBase P).X.toSchPseudofunctor ⟶ (OnBase Q).X.toSchPseudofunctor) ≫
      ((StackOver.ofSliceMap Q.property.1 T.property.1 Q.property.2 T.property.2 b).left :
        (OnBase Q).X.toSchPseudofunctor ⟶ (OnBase T).X.toSchPseudofunctor))
      (((StackOver.ofSliceMap P.property.1 R.property.1 P.property.2 R.property.2 c).left :
        (OnBase P).X.toSchPseudofunctor ⟶ (OnBase R).X.toSchPseudofunctor) ≫
      ((StackOver.ofSliceMap R.property.1 T.property.1 R.property.2 T.property.2 d).left :
        (OnBase R).X.toSchPseudofunctor ⟶ (OnBase T).X.toSchPseudofunctor))) := by
  obtain ⟨i⟩ := StackOver.ofSliceMap_congr P.property.1 T.property.1
    P.property.2 T.property.2 (a ≫ b) (c ≫ d) e he
  let j := StackOver.ofSliceMapComp P.property.1 Q.property.1 T.property.1
    P.property.2 Q.property.2 T.property.2 a b (a ≫ b)
    (Pseudofunctor.CoGrothendieck.mapCompIso a b).symm (fun _ => rfl)
  let k := StackOver.ofSliceMapComp P.property.1 R.property.1 T.property.1
    P.property.2 R.property.2 T.property.2 c d (c ≫ d)
    (Pseudofunctor.CoGrothendieck.mapCompIso c d).symm (fun _ => rfl)
  exact ⟨j ≪≫ i ≪≫ k.symm⟩

/-- Evaluations of the two quotient cocones intertwine the map of torsor
quotients and the map obtained by the universal property. -/
theorem coherentStackQuotientMap_comm_concrete
    (Q : CoherentStackActionQuotient A) (R : CoherentStackActionQuotient B)
    (α : A.action ⟶ B.action)
    (dA : (stackActionQuotientSlicePresentation G X A).1 ⟶ Q.stack.val)
    (dB : (stackActionQuotientSlicePresentation G Y B).1 ⟶ R.stack.val)
    (hdA : IsTorsorQuotientCoconeEvaluationId G X Q.stack A Q.quotient dA)
    (hdB : IsTorsorQuotientCoconeEvaluationId G Y R.stack B R.quotient dB) :
    let hPA := stackActionQuotient_isStack G X A _ _ (stackActionQuotientSlicePresentation G X A).2.property
    let hPB := stackActionQuotient_isStack G Y B _ _ (stackActionQuotientSlicePresentation G Y B).2.property
    let DA := StackOver.ofSliceMap hPA.1 Q.stack.property.1 hPA.2 Q.stack.property.2 dA
    let DB := StackOver.ofSliceMap hPB.1 R.stack.property.1 hPB.2 R.stack.property.2 dB
    Nonempty (@CategoryTheory.Iso
      ((stackActionQuotient G X A).X.toSchPseudofunctor ⟶ (OnBase R.stack).X.toSchPseudofunctor) _
      ((DA.left : (stackActionQuotient G X A).X.toSchPseudofunctor ⟶
        (OnBase Q.stack).X.toSchPseudofunctor) ≫ (coherentStackQuotientMap G Q R α).left)
      ((stackActionQuotientMap G X Y A B α).left ≫
      (DB.left : (stackActionQuotient G Y B).X.toSchPseudofunctor ⟶
        (OnBase R.stack).X.toSchPseudofunctor))) := by
  let f := (Q.essSurj R.stack (α ≫ R.quotient)).choose
  obtain ⟨hf⟩ := (Q.essSurj R.stack (α ≫ R.quotient)).choose_spec
  have h₁ := IsTorsorQuotientCoconeEvaluationId.postcomp G
    (X := X) (Z := Q.stack) (W := R.stack) (A := A) (c := Q.quotient)
    (c' := α ≫ R.quotient) (d := dA) f hf hdA
  have h₂ := IsTorsorQuotientCoconeEvaluationId.precomp_sliceMap G
    (X := X) (Y := Y) (Z := R.stack) (A := A) (B := B) α (c := R.quotient) (d := dB) hdB
  obtain ⟨e, he⟩ := IsTorsorQuotientCoconeEvaluationId.existsIso G h₁ h₂
  let PA := stackActionQuotientSlicePresentation G X A
  let PB := stackActionQuotientSlicePresentation G Y B
  exact ofSliceMap_square_of_total
    (P := ⟨PA.1, stackActionQuotient_isStack G X A PA.1 PA.2.val PA.2.property⟩)
    (Q := Q.stack) (T := R.stack)
    (R := ⟨PB.1, stackActionQuotient_isStack G Y B PB.1 PB.2.val PB.2.property⟩)
    dA f (stackActionQuotientSliceMap G X Y A B α) dB e he

/-- An evaluation of the universal cocone is a fibrewise equivalence if
the presentation carries an identity evaluation compatible with this map. -/
theorem quotientEvaluation_isFiberwiseEquiv
    (Q : CoherentStackActionQuotient A)
    (q : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G)
      (stackActionQuotientSlicePresentation G X A).1).action)
    (d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Q.stack.val)
    (hd : IsTorsorQuotientCoconeEvaluationId G X Q.stack A Q.quotient d)
    (hq : IsTorsorQuotientCoconeEvaluationId G X
      ⟨(stackActionQuotientSlicePresentation G X A).1,
        stackActionQuotient_isStack G X A _ _ (stackActionQuotientSlicePresentation G X A).2.property⟩
      A q (𝟙 _))
    (i : q ≫ (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.whiskerLeft d ≅
        Q.quotient) :
    let hP := stackActionQuotient_isStack G X A _ _ (stackActionQuotientSlicePresentation G X A).2.property
    (StackOver.ofSliceMap hP.1 Q.stack.property.1 hP.2 Q.stack.property.2 d).left.IsFiberwiseEquiv := by
  let P := stackActionQuotientSlicePresentation G X A
  let T : FppfSliceStack S := ⟨P.1, stackActionQuotient_isStack G X A P.1 P.2.val P.2.property⟩
  obtain ⟨e, ⟨he⟩, ⟨ed⟩⟩ := Q.exists_section_of_coconeIso T q d i
  have hde := IsTorsorQuotientCoconeEvaluationId.postcomp G (X := X) (Z := Q.stack)
    (W := T) (A := A) (c := Q.quotient) (c' := q) (d := d) e he hd
  obtain ⟨t, ht⟩ := IsTorsorQuotientCoconeEvaluationId.existsIso G (Z := T) hde hq
  obtain ⟨de, -⟩ := exists_strongTransIso_of_total (d ≫ e) (𝟙 T.val) t ht
  refine StackOver.ofSliceMap_isFiberwiseEquiv T.property.1 Q.stack.property.1
    T.property.2 Q.stack.property.2 d ?_
  intro U
  let a := LocallyDiscrete.mk (Opposite.op U)
  exact CategoryTheory.Equivalence.isEquivalence_functor (CategoryTheory.Equivalence.mk (d.app a).toFunctor (e.app a).toFunctor
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp de.symm a))
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ed a)))

end HodgeAtoms.Stack
