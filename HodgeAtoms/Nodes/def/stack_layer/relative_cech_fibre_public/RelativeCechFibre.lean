module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

@[expose] public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits
open scoped Bicategory Pseudofunctor.StrongTrans

universe u₁ u₂ u₃ v₁ v₂ v₃ w

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]

/-- Over an object of the source of `f`, choose an indexed family of lifts along `t`,
with an isomorphism over the common target for each lift. -/
@[blueprint "relative_cech_fibre"]
def RelativeCechFibre (f : A ⥤ C) (t : B ⥤ C) (I : Type w) :=
  CategoricalPullback (Functor.pi' (fun _ : I => f)) (Functor.pi (fun _ : I => t))

namespace RelativeCechFibre

instance (f : A ⥤ C) (t : B ⥤ C) (I : Type w) :
    Category (RelativeCechFibre f t I) :=
  inferInstanceAs (Category (CategoricalPullback _ _))

variable {f : A ⥤ C} {t : B ⥤ C}

/-- Change the index set by precomposition, keeping the object over which the lifts are taken. -/
@[blueprint "HodgeAtoms.Stack.RelativeCechFibre.reindex"]
def reindex {I J : Type w} (r : J → I) : RelativeCechFibre f t I ⥤ RelativeCechFibre f t J where
  obj x := ⟨x.fst, fun j => x.snd (r j),
    ⟨fun j => x.iso.hom (r j), fun j => x.iso.inv (r j),
      funext fun j => congrFun x.iso.hom_inv_id (r j),
      funext fun j => congrFun x.iso.inv_hom_id (r j)⟩⟩
  map k := ⟨k.fst, fun j => k.snd (r j), funext fun j => congrFun k.w (r j)⟩



end RelativeCechFibre
section

variable (I : Type w)

/-- The pseudofunctor taking a category to its category of indexed families. -/
def catPower : Cat.{v₁, u₁} ⥤ᵖ Cat.{max w v₁, max w u₁} where
  obj A := Cat.of (I → A)
  map F := (Functor.pi (fun _ : I => F.toFunctor)).toCatHom
  map₂ η := (NatTrans.pi (fun _ : I => η.toNatTrans)).toCatHom₂
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left F _ _ η := by
    ext x
    funext i
    let a := η.toNatTrans.app (F.toFunctor.obj (x i))
    change a = 𝟙 _ ≫ a ≫ 𝟙 _
    simp
  map₂_whisker_right η H := by
    ext x
    funext i
    let a := H.toFunctor.map (η.toNatTrans.app (x i))
    change a = 𝟙 _ ≫ a ≫ 𝟙 _
    simp
  map₂_associator F G H := by
    ext x
    funext i
    change 𝟙 _ = 𝟙 _ ≫ H.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  map₂_left_unitor F := by
    ext x
    funext i
    change 𝟙 _ = 𝟙 _ ≫ F.toFunctor.map (𝟙 _) ≫ 𝟙 _
    simp
  map₂_right_unitor F := by
    ext x
    funext i
    change 𝟙 (F.toFunctor.obj (x i)) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp

end

end HodgeAtoms.Stack
