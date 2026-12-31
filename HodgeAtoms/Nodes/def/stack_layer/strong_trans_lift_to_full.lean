module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w₁ w₂ w₃ v₂ u₂

section LiftToFull

variable {B : Type w₁} [Bicategory.{w₃, w₂, w₁} B] {F G : B ⥤ᵖ Cat.{v₂, u₂}}
  (α : F.StrongTrans G) (R : G.ObjectProperty) [R.IsClosedUnderMapObj]
  (h : ∀ (T : B) (x : F.obj T), R.prop T ((α.app T).toFunctor.obj x))

/-- The lift of a strong transformation to a full sub-pseudofunctor: if every component object
of `α` satisfies the object property `R`, then `α` lifts to a strong transformation into the
full sub-pseudofunctor on `R`, with the same components on underlying objects. -/
noncomputable abbrev strongTransLiftToFull : F.StrongTrans R.fullsubcategory where
  app T := ((R.prop T).lift (α.app T).toFunctor (h T)).toCatHom
  naturality f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x => (R.prop _).isoMk ((Cat.Hom.toNatIso (α.naturality f)).app x))
    (fun {x y} φ => by
      apply ObjectProperty.hom_ext
      exact (Cat.Hom.toNatIso (α.naturality f)).hom.naturality φ))
  naturality_naturality := by
    intro a b f g hη
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    apply ObjectProperty.hom_ext
    exact congrArg (fun β => β.toNatTrans.app x) (α.naturality_naturality hη)
  naturality_id := by
    intro a
    ext x
    apply ObjectProperty.hom_ext
    exact congrArg (fun β => β.toNatTrans.app x) (α.naturality_id a)
  naturality_comp := by
    intro a b c f g
    ext x
    apply ObjectProperty.hom_ext
    exact congrArg (fun β => β.toNatTrans.app x) (α.naturality_comp f g)

end LiftToFull

end HodgeAtoms.Stack
