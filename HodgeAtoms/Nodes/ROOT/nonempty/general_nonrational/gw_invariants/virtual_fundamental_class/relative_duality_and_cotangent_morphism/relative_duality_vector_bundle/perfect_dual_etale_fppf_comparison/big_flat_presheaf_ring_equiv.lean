module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Ring
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal

@[expose] public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

/-- Presheaves of commutative rings as commutative ring objects in presheaves of sets. -/
@[blueprint "big_flat_presheaf_ring_equiv"]
noncomputable def presheafCommRingEquiv {D : Type u} [Category.{v} D] :
    (Dᵒᵖ ⥤ CommRingCat.{w}) ≌ CommRingObjCat (Dᵒᵖ ⥤ Type w) := by
  let commRingObjOfPresheaf (P : Dᵒᵖ ⥤ CommRingCat.{w}) :
      CommRingObjCat (Dᵒᵖ ⥤ Type w) :=
    { X := P ⋙ (forget CommRingCat.{w})
      commRingObj :=
        { zero := { app := fun U => TypeCat.ofHom
                      (fun _ => 0 : PUnit → (P ⋙ forget CommRingCat.{w}).obj U)
                    naturality := by
                      intro U V f; ext x; exact (P.map f).hom.map_zero.symm }
          add := { app := fun U => TypeCat.ofHom
                      (fun p => p.1 + p.2 :
                      (P ⋙ forget CommRingCat.{w}).obj U × (P ⋙ forget CommRingCat.{w}).obj U →
                      (P ⋙ forget CommRingCat.{w}).obj U)
                   naturality := by
                     intro U V f; ext x; exact ((P.map f).hom.map_add x.1 x.2).symm }
          neg := { app := fun U => TypeCat.ofHom
                      (fun x => -x :
                      (P ⋙ forget CommRingCat.{w}).obj U → (P ⋙ forget CommRingCat.{w}).obj U)
                   naturality := by
                     intro U V f; ext x; exact ((P.map f).hom.map_neg x).symm }
          one := { app := fun U => TypeCat.ofHom
                      (fun _ => 1 : PUnit → (P ⋙ forget CommRingCat.{w}).obj U)
                   naturality := by
                     intro U V f; ext x; exact (P.map f).hom.map_one.symm }
          mul := { app := fun U => TypeCat.ofHom
                      (fun p => p.1 * p.2 :
                      (P ⋙ forget CommRingCat.{w}).obj U × (P ⋙ forget CommRingCat.{w}).obj U →
                      (P ⋙ forget CommRingCat.{w}).obj U)
                   naturality := by
                     intro U V f; ext x; exact ((P.map f).hom.map_mul x.1 x.2).symm }
          zero_add := by ext U x; exact zero_add (M := (P ⋙ forget CommRingCat.{w}).obj U) x.2
          add_zero := by ext U x; exact add_zero (M := (P ⋙ forget CommRingCat.{w}).obj U) x.1
          add_assoc := by ext U x; exact add_assoc (G := (P ⋙ forget CommRingCat.{w}).obj U) x.1.1 x.1.2 x.2
          left_neg := by ext U x; exact neg_add_cancel (G := (P ⋙ forget CommRingCat.{w}).obj U) x
          right_neg := by ext U x; exact add_neg_cancel (G := (P ⋙ forget CommRingCat.{w}).obj U) x
          add_comm := by ext U x; exact add_comm (G := (P ⋙ forget CommRingCat.{w}).obj U) x.2 x.1
          one_mul := by ext U x; exact one_mul (M := (P ⋙ forget CommRingCat.{w}).obj U) x.2
          mul_one := by ext U x; exact mul_one (M := (P ⋙ forget CommRingCat.{w}).obj U) x.1
          mul_assoc := by ext U x; exact mul_assoc (G := (P ⋙ forget CommRingCat.{w}).obj U) x.1.1 x.1.2 x.2
          mul_add := by ext U x; exact mul_add (R := (P ⋙ forget CommRingCat.{w}).obj U) x.1 x.2.1 x.2.2
          add_mul := by ext U x; exact add_mul (R := (P ⋙ forget CommRingCat.{w}).obj U) x.1.1 x.1.2 x.2
          mul_comm := by ext U x; exact mul_comm (G := (P ⋙ forget CommRingCat.{w}).obj U) x.2 x.1 } }
  let commRingObjFunctor : (Dᵒᵖ ⥤ CommRingCat.{w}) ⥤ CommRingObjCat (Dᵒᵖ ⥤ Type w) := {
    obj P := commRingObjOfPresheaf P
    map {P₁ P₂} f := by
      letI := (commRingObjOfPresheaf P₁).commRingObj
      letI := (commRingObjOfPresheaf P₂).commRingObj
      exact
        { hom := Functor.whiskerRight f (forget CommRingCat.{w})
          isRingHom :=
            { zero_hom := by ext U x; exact (f.app U).hom.map_zero
              add_hom := by ext U x; exact (f.app U).hom.map_add x.1 x.2
              one_hom := by ext U x; exact (f.app U).hom.map_one
              mul_hom := by ext U x; exact (f.app U).hom.map_mul x.1 x.2 } }
    map_id P := by ext1; rfl
    map_comp f g := by ext1; rfl }
  let commRingObjSectionsCommRing (R : CommRingObjCat (Dᵒᵖ ⥤ Type w)) (U : Dᵒᵖ) :
      CommRing (R.X.obj U) :=
    letI : Add (R.X.obj U) :=
      ⟨fun a b => ConcreteCategory.hom (CC := fun X ↦ X) ((AddMonObj.add (X := R.X)).app U) (a, b)⟩
    letI : Mul (R.X.obj U) :=
      ⟨fun a b => ConcreteCategory.hom (CC := fun X ↦ X) ((MonObj.mul (X := R.X)).app U) (a, b)⟩
    letI : Neg (R.X.obj U) :=
      ⟨fun a => ConcreteCategory.hom (CC := fun X ↦ X) ((AddGrpObj.neg (X := R.X)).app U) a⟩
    letI : Zero (R.X.obj U) :=
      ⟨ConcreteCategory.hom (CC := fun X ↦ X) ((AddMonObj.zero (X := R.X)).app U) PUnit.unit⟩
    letI : One (R.X.obj U) :=
      ⟨ConcreteCategory.hom (CC := fun X ↦ X) ((MonObj.one (X := R.X)).app U) PUnit.unit⟩
    CommRing.ofMinimalAxioms
      (fun a b c => ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (AddMonObj.add_assoc R.X) U) (((a, b), c) : _))
      (fun a => ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (AddMonObj.zero_add R.X) U) ((PUnit.unit, a) : _))
      (fun a => ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (AddGrpObj.left_neg R.X) U) a)
      (fun a b c => ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (MonObj.mul_assoc R.X) U) (((a, b), c) : _))
      (fun a b => ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (IsCommMonObj.mul_comm R.X) U) ((b, a) : _))
      (fun a => ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (MonObj.one_mul R.X) U) ((PUnit.unit, a) : _))
      (fun a b c => ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (RingObj.mul_add R.X) U) ((a, (b, c)) : _))
  let presheafOfCommRingObj (R : CommRingObjCat (Dᵒᵖ ⥤ Type w)) :
      Dᵒᵖ ⥤ CommRingCat.{w} := {
    obj U := letI := commRingObjSectionsCommRing R U; CommRingCat.of (R.X.obj U)
    map {U V} f :=
      letI := commRingObjSectionsCommRing R U
      letI := commRingObjSectionsCommRing R V
      CommRingCat.ofHom
        { toFun := fun x => ConcreteCategory.hom (CC := fun X ↦ X) (R.X.map f) x
          map_zero' := ConcreteCategory.congr_hom (CC := fun X ↦ X)
            ((AddMonObj.zero (X := R.X)).naturality f).symm PUnit.unit
          map_add' a b := ConcreteCategory.congr_hom (CC := fun X ↦ X)
            ((AddMonObj.add (X := R.X)).naturality f).symm (a, b)
          map_one' := ConcreteCategory.congr_hom (CC := fun X ↦ X)
            ((MonObj.one (X := R.X)).naturality f).symm PUnit.unit
          map_mul' a b := ConcreteCategory.congr_hom (CC := fun X ↦ X)
            ((MonObj.mul (X := R.X)).naturality f).symm (a, b) }
    map_id U := by
      ext x; exact ConcreteCategory.congr_hom (CC := fun X ↦ X) (R.X.map_id U) x
    map_comp f g := by
      ext x; exact ConcreteCategory.congr_hom (CC := fun X ↦ X) (R.X.map_comp f g) x }
  let commRingObjInverse :
      CommRingObjCat (Dᵒᵖ ⥤ Type w) ⥤ (Dᵒᵖ ⥤ CommRingCat.{w}) := {
    obj R := presheafOfCommRingObj R
    map {R R'} g :=
      { app U :=
          letI := commRingObjSectionsCommRing R U
          letI := commRingObjSectionsCommRing R' U
          CommRingCat.ofHom
            { toFun := fun x => ConcreteCategory.hom (CC := fun X ↦ X) (g.hom.app U) x
              map_zero' := ConcreteCategory.congr_hom (CC := fun X ↦ X)
                (NatTrans.congr_app (IsAddMonHom.zero_hom g.hom) U) PUnit.unit
              map_add' a b := ConcreteCategory.congr_hom (CC := fun X ↦ X)
                (NatTrans.congr_app (IsAddMonHom.add_hom g.hom) U) (a, b)
              map_one' := ConcreteCategory.congr_hom (CC := fun X ↦ X)
                (NatTrans.congr_app (IsMonHom.one_hom g.hom) U) PUnit.unit
              map_mul' a b := ConcreteCategory.congr_hom (CC := fun X ↦ X)
                (NatTrans.congr_app (IsMonHom.mul_hom g.hom) U) (a, b) }
        naturality U V f := by
          ext x; exact ConcreteCategory.congr_hom (CC := fun X ↦ X) (g.hom.naturality f) x }
    map_id R := by ext U x; rfl
    map_comp f g := by ext U x; rfl }
  exact {
    functor := commRingObjFunctor
    inverse := commRingObjInverse
    unitIso := NatIso.ofComponents
      (fun P => NatIso.ofComponents
        (fun U => RingEquiv.toCommRingCatIso (R := P.obj U)
          (S := ((commRingObjInverse).obj ((commRingObjFunctor).obj P)).obj U)
          { Equiv.refl (P.obj U) with
            map_mul' := fun _ _ => rfl
            map_add' := fun _ _ => rfl })
        (by intros; ext; rfl))
      (by intros; ext U x; rfl)
    counitIso := NatIso.ofComponents
      (fun R => Iso.refl R)
      (by intros; ext U x; rfl)
    functor_unitIso_comp P := by ext U x; rfl }

end HodgeAtoms.Stack
