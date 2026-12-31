module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientSliceMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.abstract_edge
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.edge_of_normal_form
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

section SliceComparison

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- The target of the chosen total-category comparison isomorphism for
`stackActionQuotientSliceMap`. -/
abbrev ForgetComparisonTarget (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    (stackActionQuotientSlicePresentation G X A).1.CoGrothendieck ⥤
      (stackActionQuotientSlicePresentation G Y D).1.CoGrothendieck :=
  ((stackActionQuotientSlicePresentation G X A).2.val.functor ⋙
      stackActionQuotientTotalMap G f) ⋙
    (stackActionQuotientSlicePresentation G Y D).2.val.inverse

/-- The chosen isomorphism between the total functor of `stackActionQuotientSliceMap` and
`ForgetComparisonTarget`, which is `esMap` of `stackActionQuotientSliceForgetComparison`. -/
private noncomputable def forgetComparisonEsMap (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G X Y A D f) ≅
      ForgetComparisonTarget G X Y A D f := by
  let P := stackActionQuotientSlicePresentation G X A
  let Q := stackActionQuotientSlicePresentation G Y D
  have hQ := stackActionQuotient_isStack G Y D Q.1 Q.2.val Q.2.property
  let q := stackActionQuotientProjection G D
  let m := stackActionQuotientTotalMap G f
  let fM := ((P.2.val.functor ⋙ m) ⋙ Q.2.val.inverse : P.1.CoGrothendieck ⥤ Q.1.CoGrothendieck)
  let inverseOver : Q.2.val.inverse ⋙ Pseudofunctor.CoGrothendieck.forget Q.1 ≅ q :=
    isoWhiskerLeft Q.2.val.inverse (eqToIso Q.2.property.symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight Q.2.val.counitIso q ≪≫
      Functor.leftUnitor q
  let overM : fM ⋙ Pseudofunctor.CoGrothendieck.forget Q.1 ≅
      Pseudofunctor.CoGrothendieck.forget P.1 :=
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft (P.2.val.functor ⋙ m) inverseOver ≪≫
      eqToIso ((Functor.assoc _ _ _).trans
        ((congrArg (P.2.val.functor ⋙ ·) (stackActionQuotientTotalMap_comp_projection G f)).trans
          P.2.property))
  exact Classical.choose (Classical.choose_spec (strongTrans_of_fibredFunctor hQ.1 fM overM))

/-- The forgetful comparison, written as the composite of its definition. -/
private theorem stackActionQuotientSliceForgetComparison_def' (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    let P := stackActionQuotientSlicePresentation G X A
    let Q := stackActionQuotientSlicePresentation G Y D
    let m := stackActionQuotientTotalMap G f
    let UD := Pseudofunctor.CoGrothendieck.forget
      (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G D).toPseudofunctor.comp
        (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor')
    stackActionQuotientSliceForgetComparison G X Y A D f =
      Functor.isoWhiskerRight (forgetComparisonEsMap G X Y A D f)
          (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G Y D)) ≪≫
        Functor.isoWhiskerLeft ((P.2.val.functor ⋙ m) ⋙ Q.2.val.inverse)
          (stackActionQuotientSlicePresentationForgetIso G Y D) ≪≫
        Functor.associator (P.2.val.functor ⋙ m) Q.2.val.inverse (Q.2.val.functor ⋙ UD) ≪≫
        Functor.isoWhiskerLeft (P.2.val.functor ⋙ m)
          ((Functor.associator Q.2.val.inverse Q.2.val.functor UD).symm ≪≫
            Functor.isoWhiskerRight Q.2.val.counitIso UD ≪≫ Functor.leftUnitor UD) ≪≫
        Functor.associator P.2.val.functor m UD ≪≫
        (stackActionQuotientSlicePresentationForgetIso G X A).symm := by
  rfl

/-- The associator-free normal form of the forget-comparison isomorphism: the composite built
from `e`, the forgetful isomorphisms and `c` equals `stackActionQuotientSliceForgetComparison`. -/
private theorem stackActionQuotientSliceForgetComparison_normalForm (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    Functor.isoWhiskerRight (forgetComparisonEsMap G X Y A D f) (Pseudofunctor.CoGrothendieck.map
        (stackActionQuotientSliceForget G Y D)) ≪≫
      Functor.isoWhiskerLeft (ForgetComparisonTarget G X Y A D f)
        (stackActionQuotientSlicePresentationForgetIso G Y D) ≪≫
      Functor.isoWhiskerRight
        (Functor.associator
            ((stackActionQuotientSlicePresentation G X A).2.val.functor ⋙
              stackActionQuotientTotalMap G f)
            (stackActionQuotientSlicePresentation G Y D).2.val.inverse
            (stackActionQuotientSlicePresentation G Y D).2.val.functor ≪≫
          Functor.isoWhiskerLeft
            ((stackActionQuotientSlicePresentation G X A).2.val.functor ⋙
              stackActionQuotientTotalMap G f)
            (stackActionQuotientSlicePresentation G Y D).2.val.counitIso ≪≫
          Functor.rightUnitor
            ((stackActionQuotientSlicePresentation G X A).2.val.functor ⋙
              stackActionQuotientTotalMap G f))
        (Pseudofunctor.CoGrothendieck.forget
          (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G D).toPseudofunctor.comp
            (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor')) ≪≫
      (stackActionQuotientSlicePresentationForgetIso G X A).symm =
    stackActionQuotientSliceForgetComparison G X Y A D f := by
  refine Eq.trans ?_ (stackActionQuotientSliceForgetComparison_def' G X Y A D f).symm
  exact (forgetComparison_normalForm
    (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G X Y A D f))
    (stackActionQuotientSlicePresentation G X A).2.val.functor
    (stackActionQuotientSlicePresentation G Y D).2.val.functor
    (stackActionQuotientTotalMap G f)
    (Pseudofunctor.CoGrothendieck.forget
      (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G D).toPseudofunctor.comp
        (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'))
    (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G Y D))
    (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G X A))
    (stackActionQuotientSlicePresentationForgetIso G Y D)
    (stackActionQuotientSlicePresentationForgetIso G X A)
    ((stackActionQuotientSlicePresentation G Y D).2.val.inverse)
    (stackActionQuotientSlicePresentation G Y D).2.val.counitIso
    (forgetComparisonEsMap G X Y A D f)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Total-category form of the compatibility between the forgetful comparison and the
presentation of an action quotient. -/
theorem stackActionQuotientSliceForgetComparison_edge (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    ∃ a : Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G X Y A D f) ⋙
          (stackActionQuotientSlicePresentation G Y D).2.val.functor ≅
        (stackActionQuotientSlicePresentation G X A).2.val.functor ⋙ stackActionQuotientTotalMap G f,
      ∀ x, (stackActionQuotientSliceForgetComparison G X Y A D f).hom.app x ≫
          (stackActionQuotientSlicePresentationForgetIso G X A).hom.app x =
        (stackActionQuotientSlicePresentationForgetIso G Y D).hom.app
            ((Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G X Y A D f)).obj x) ≫
          (Pseudofunctor.CoGrothendieck.forget
            (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G D).toPseudofunctor.comp
              (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor')).map (a.hom.app x) := by
  let P := stackActionQuotientSlicePresentation G X A
  let Q := stackActionQuotientSlicePresentation G Y D
  let m := stackActionQuotientTotalMap G f
  let s := Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G X Y A D f)
  let qY := Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G Y D)
  let qX := Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G X A)
  let UD := Pseudofunctor.CoGrothendieck.forget
    (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G D).toPseudofunctor.comp
      (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor')
  let e := forgetComparisonEsMap G X Y A D f
  let c : ForgetComparisonTarget G X Y A D f ⋙ Q.2.val.functor ≅ P.2.val.functor ⋙ m :=
    Functor.associator (P.2.val.functor ⋙ m) Q.2.val.inverse Q.2.val.functor ≪≫
      Functor.isoWhiskerLeft (P.2.val.functor ⋙ m) Q.2.val.counitIso ≪≫
      Functor.rightUnitor (P.2.val.functor ⋙ m)
  exact exists_edge_of_normalForm
    (X0 := P.1.CoGrothendieck) (Y0 := Q.1.CoGrothendieck) (TY := StackActionQuotientTotal G D)
    s Q.2.val.functor (P.2.val.functor ⋙ m) UD qY qX
    (stackActionQuotientSlicePresentationForgetIso G Y D)
    (stackActionQuotientSlicePresentationForgetIso G X A)
    (ForgetComparisonTarget G X Y A D f) e c
    (stackActionQuotientSliceForgetComparison G X Y A D f)
    (stackActionQuotientSliceForgetComparison_normalForm G X Y A D f)

end SliceComparison

end HodgeAtoms.Stack
