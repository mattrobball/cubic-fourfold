module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Continuous

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe v w w'

/-- For an inverse image left adjoint to restriction along a continuous functor, the unit point
of a representable restricts along a commuting square as the pushforward of the unit point. -/
theorem unitPoint_restrict
    {E : Type w} [Category.{v} E] {F : Type w'} [Category.{v} F]
    (M : GrothendieckTopology E) (N : GrothendieckTopology F)
    [HasWeakSheafify M (Type v)] (T : E ⥤ F) [T.IsContinuous M N]
    {L : Sheaf M (Type v) ⥤ Sheaf N (Type v)}
    (adj : L ⊣ T.sheafPushforwardContinuous (Type v) M N)
    {V V1 : E} (a : V1 ⟶ V) {X Y : F} (f : Y ⟶ X) (h : X ⟶ T.obj V) (h' : Y ⟶ T.obj V1)
    (w : f ≫ h = h' ≫ T.map a) :
    (L.obj ((presheafToSheaf M (Type v)).obj (yoneda.obj V))).obj.map f.op
        ((L.obj ((presheafToSheaf M (Type v)).obj (yoneda.obj V))).obj.map h.op
          ((adj.unit.app ((presheafToSheaf M (Type v)).obj (yoneda.obj V))).hom.app (op V)
            (((sheafificationAdjunction M (Type v)).unit.app (yoneda.obj V)).app (op V) (𝟙 V)))) =
      (L.map ((presheafToSheaf M (Type v)).map (yoneda.map a))).hom.app (op Y)
        ((L.obj ((presheafToSheaf M (Type v)).obj (yoneda.obj V1))).obj.map h'.op
          ((adj.unit.app ((presheafToSheaf M (Type v)).obj (yoneda.obj V1))).hom.app (op V1)
            (((sheafificationAdjunction M (Type v)).unit.app (yoneda.obj V1)).app (op V1)
              (𝟙 V1)))) := by
  let yS := presheafToSheaf M (Type v)
  let η := (sheafificationAdjunction M (Type v)).unit
  let pt : ∀ Z : E, (yS.obj (yoneda.obj Z)).obj.obj (op Z) := fun Z =>
    (η.app (yoneda.obj Z)).app (op Z) (𝟙 Z)
  have h1 : (yS.map (yoneda.map a)).hom.app (op V1) (pt V1) =
      (yS.obj (yoneda.obj V)).obj.map a.op (pt V) := by
    have n1 : (η.app (yoneda.obj V)).app (op V1) ((yoneda.map a).app (op V1) (𝟙 V1)) =
        (yS.map (yoneda.map a)).hom.app (op V1) (pt V1) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality (yoneda.map a)) (op V1))
        (𝟙 V1)
    have n2 : (η.app (yoneda.obj V)).app (op V1) ((yoneda.obj V).map a.op (𝟙 V)) =
        (yS.obj (yoneda.obj V)).obj.map a.op (pt V) :=
      NatTrans.naturality_apply (η.app (yoneda.obj V)) a.op (𝟙 V)
    refine n1.symm.trans (Eq.trans ?_ n2)
    exact congrArg ((η.app (yoneda.obj V)).app (op V1))
      ((Category.id_comp a).trans (Category.comp_id a).symm)
  have h2 : (L.map (yS.map (yoneda.map a))).hom.app (op (T.obj V1))
        ((adj.unit.app (yS.obj (yoneda.obj V1))).hom.app (op V1) (pt V1)) =
      (L.obj (yS.obj (yoneda.obj V))).obj.map (T.map a).op
        ((adj.unit.app (yS.obj (yoneda.obj V))).hom.app (op V) (pt V)) := by
    have n1 : (adj.unit.app (yS.obj (yoneda.obj V))).hom.app (op V1)
          ((yS.map (yoneda.map a)).hom.app (op V1) (pt V1)) =
        (L.map (yS.map (yoneda.map a))).hom.app (op (T.obj V1))
          ((adj.unit.app (yS.obj (yoneda.obj V1))).hom.app (op V1) (pt V1)) :=
      congrArg (fun k => k.hom.app (op V1) (pt V1))
        (adj.unit.naturality (yS.map (yoneda.map a)))
    have n2 : (adj.unit.app (yS.obj (yoneda.obj V))).hom.app (op V1)
          ((yS.obj (yoneda.obj V)).obj.map a.op (pt V)) =
        (L.obj (yS.obj (yoneda.obj V))).obj.map (T.map a).op
          ((adj.unit.app (yS.obj (yoneda.obj V))).hom.app (op V) (pt V)) :=
      NatTrans.naturality_apply (adj.unit.app (yS.obj (yoneda.obj V))).hom a.op (pt V)
    rw [h1] at n1
    exact n1.symm.trans n2
  have n3 := NatTrans.naturality_apply (L.map (yS.map (yoneda.map a))).hom h'.op
    ((adj.unit.app (yS.obj (yoneda.obj V1))).hom.app (op V1) (pt V1))
  refine Eq.trans ?_ n3.symm
  rw [h2]
  have hcomp : ∀ z : (L.obj (yS.obj (yoneda.obj V))).obj.obj (op (T.obj V)),
      (L.obj (yS.obj (yoneda.obj V))).obj.map f.op
          ((L.obj (yS.obj (yoneda.obj V))).obj.map h.op z) =
        (L.obj (yS.obj (yoneda.obj V))).obj.map h'.op
          ((L.obj (yS.obj (yoneda.obj V))).obj.map (T.map a).op z) := by
    intro z
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, w]
  exact hcomp _

end HodgeAtoms.Stack
