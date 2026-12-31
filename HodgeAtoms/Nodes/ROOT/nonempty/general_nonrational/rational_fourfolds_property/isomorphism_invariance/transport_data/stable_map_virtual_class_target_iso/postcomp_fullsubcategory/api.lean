module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_fullsubcategory
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_fullsubcategory

public section

open CategoryTheory CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor.ObjectProperty

universe w v u u' v'

variable {B : Type u} [Bicategory.{w, v} B]
variable {F G : Pseudofunctor B Cat.{v', u'}}
variable (P : F.ObjectProperty) [P.IsClosedUnderMapObj]
variable (Q : G.ObjectProperty) [Q.IsClosedUnderMapObj]

open scoped Pseudofunctor.StrongTrans

/-- On an object, the restricted transformation applies the original transformation. -/
theorem restrictStrongTrans_app_obj (α : F ⟶ G)
    (hPQ : ∀ {X : B} {M : F.obj X}, P.prop X M → Q.prop X ((α.app X).toFunctor.obj M))
    (X : B) (M : P.fullsubcategory.obj X) :
    ((restrictStrongTrans P Q α hPQ).app X).toFunctor.obj M =
      ⟨(α.app X).toFunctor.obj M.obj, hPQ M.property⟩ := by
  rfl

/-- On underlying objects, the restricted fibre functor applies the original transformation. -/
theorem restrictApp_obj_obj (α : F ⟶ G)
    (hPQ : ∀ {X : B} {M : F.obj X}, P.prop X M → Q.prop X ((α.app X).toFunctor.obj M))
    (X : B) (M : P.Obj X) :
    ((restrictApp P Q α hPQ X).obj M).obj = (α.app X).toFunctor.obj M.obj := by
  rfl

/-- The restricted fibre functor is fully faithful when the original fibre functor is. -/
noncomputable def restrictApp_fullyFaithful (α : F ⟶ G)
    (hPQ : ∀ {X : B} {M : F.obj X}, P.prop X M → Q.prop X ((α.app X).toFunctor.obj M))
    (X : B) (hα : (α.app X).toFunctor.FullyFaithful) :
    (restrictApp P Q α hPQ X).FullyFaithful := by
  have hι : ((P.prop X).ι).FullyFaithful := (P.prop X).fullyFaithfulι
  have hcomp : ((P.prop X).ι ⋙ (α.app X).toFunctor).FullyFaithful := hι.comp hα
  have e : ((P.prop X).ι ⋙ (α.app X).toFunctor) ≅
      (restrictApp P Q α hPQ X ⋙ (Q.prop X).ι) := Iso.refl _
  have hLift : (restrictApp P Q α hPQ X ⋙ (Q.prop X).ι).FullyFaithful :=
    hcomp.ofIso e
  exact Functor.FullyFaithful.ofCompFaithful (G := (Q.prop X).ι) hLift

/-- The restricted fibre functor is essentially surjective when an inverse transformation
preserves the property back and composes back to the identity on underlying objects. -/
theorem restrictApp_essSurj_of_inverse (α : F ⟶ G)
    (hPQ : ∀ {X : B} {M : F.obj X}, P.prop X M → Q.prop X ((α.app X).toFunctor.obj M))
    (γ : G ⟶ F)
    (hQP : ∀ {X : B} {M : G.obj X}, Q.prop X M → P.prop X ((γ.app X).toFunctor.obj M))
    (X : B)
    (hcomp : ∀ (N : G.obj X),
      (α.app X).toFunctor.obj ((γ.app X).toFunctor.obj N) = N) :
    (restrictApp P Q α hPQ X).EssSurj := by
  refine ⟨fun N => ?_⟩
  refine ⟨(restrictApp Q P γ hQP X).obj N, ⟨eqToIso ?_⟩⟩
  apply ObjectProperty.FullSubcategory.ext
  rw [restrictApp_obj_obj, restrictApp_obj_obj]
  exact hcomp N.obj

/-- The restricted fibre functor is an equivalence when the original fibre functor is fully
faithful and an inverse transformation preserves the property back and composes back to the
identity on underlying objects. -/
theorem restrictApp_isEquivalence (α : F ⟶ G)
    (hPQ : ∀ {X : B} {M : F.obj X}, P.prop X M → Q.prop X ((α.app X).toFunctor.obj M))
    (γ : G ⟶ F)
    (hQP : ∀ {X : B} {M : G.obj X}, Q.prop X M → P.prop X ((γ.app X).toFunctor.obj M))
    (X : B) (hα : (α.app X).toFunctor.FullyFaithful)
    (hcomp : ∀ (N : G.obj X),
      (α.app X).toFunctor.obj ((γ.app X).toFunctor.obj N) = N) :
    (restrictApp P Q α hPQ X).IsEquivalence := by
  have hFF := restrictApp_fullyFaithful P Q α hPQ X hα
  exact ⟨hFF.faithful, hFF.full,
    restrictApp_essSurj_of_inverse P Q α hPQ γ hQP X hcomp⟩

end CategoryTheory.Pseudofunctor.ObjectProperty

end
