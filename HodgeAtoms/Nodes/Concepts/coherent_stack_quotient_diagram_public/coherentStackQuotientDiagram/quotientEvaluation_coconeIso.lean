module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientAtlas
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap

import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostcomp.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostPred.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] {X Y : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val}

/-- Equal evaluation functors determine isomorphic cocones. -/
theorem evaluationId_unique_of_map {Z : FppfSliceStack S}
    {a b : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action}
    {d d' : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val}
    (ha : IsTorsorQuotientCoconeEvaluationId G X Z A a d)
    (hb : IsTorsorQuotientCoconeEvaluationId G X Z A b d')
    (hm : Pseudofunctor.CoGrothendieck.map d = Pseudofunctor.CoGrothendieck.map d') :
    Nonempty (a ≅ b) := by
  let P := stackActionQuotientSlicePresentation G X A
  exact evalPostPred_unique G (X := X) (Z := Z) (A := A) (P := P.1) P.2.val
    (fun t => Functor.congr_obj P.2.property t) (a := a) (b := b) (d := d')
    (evalPostPred_map_congr G (A := A) (X := X) (Z := Z) (P := P.1) (L := P.2.val.functor)
      (h := fun t => Functor.congr_obj P.2.property t) (c := a) hm
      (evalPostPred_of_evaluationId G ha))
    (evalPostPred_of_evaluationId G hb)

/-- Postcompose a cocone and recover any other cocone with the same total evaluation. -/
theorem evaluationId_postcomp_self {Z : FppfSliceStack S}
    (q : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Y.val).action)
    (d₀ : (stackActionQuotientSlicePresentation G X A).1 ⟶ Y.val)
    (hq : IsTorsorQuotientCoconeEvaluationId G X Y A q d₀)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : Y.val ⟶ Z.val)
    (d' : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val)
    (hd : IsTorsorQuotientCoconeEvaluationId G X Z A c d')
    (hm : Pseudofunctor.CoGrothendieck.map (d₀ ≫ d) = Pseudofunctor.CoGrothendieck.map d') :
    Nonempty (q ≫ (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.whiskerLeft d ≅ c) :=
  evaluationId_unique_of_map G
    (IsTorsorQuotientCoconeEvaluationId.postcomp G (X := X) (Z := Y) (W := Z) (A := A)
      (c := q) (d := d₀) d (Iso.refl _) hq) hd hm

/-- Precomposition by the identity strong transformation preserves the total map. -/
theorem coGrothendieck_map_id_comp {C : Type*} [Category* C]
    {P Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} (d : P ⟶ Q) :
    Pseudofunctor.CoGrothendieck.map (𝟙 P ≫ d) = Pseudofunctor.CoGrothendieck.map d := by
  rw [Pseudofunctor.CoGrothendieck.map_comp_eq, Pseudofunctor.CoGrothendieck.map_id_eq,
    Functor.id_comp]

theorem quotientEvaluation_coconeIso
    (qA : A.action ⟶ (Grothendieck.forget
      (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp
      (stackActionQuotientSlicePresentation G X A).1)
    (hA : IsTorsorQuotientCoconeEvaluationId G X
      ⟨(stackActionQuotientSlicePresentation G X A).1,
        stackActionQuotient_isStack G X A _ _ (stackActionQuotientSlicePresentation G X A).2.property⟩
      A qA (𝟙 _))
    (Z : FppfSliceStack S) (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val)
    (hd : IsTorsorQuotientCoconeEvaluationId G X Z A c d) :
    Nonempty (qA ≫ (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.whiskerLeft d ≅ c) := by
  let P := stackActionQuotientSlicePresentation G X A
  exact evaluationId_postcomp_self G (X := X) (A := A) (Z := Z)
    (Y := ⟨P.1, stackActionQuotient_isStack G X A _ _ P.2.property⟩)
    qA (𝟙 P.1) hA c d d hd (coGrothendieck_map_id_comp d)

end HodgeAtoms.Stack
