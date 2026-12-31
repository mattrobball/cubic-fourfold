module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Functor.FullyFaithful

public section
open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- A fully faithful map of Grothendieck constructions reflects a translation with specified labels. -/
theorem strictRecoveryLift {B : Type 1} [Category.{0} B]
    {P Q : LocallyDiscrete B ⥤ᵖ Cat.{0,1}} (a : P ⟶ Q)
    (ha : (Pseudofunctor.Grothendieck.map a).Full ∧ (Pseudofunctor.Grothendieck.map a).Faithful)
    {C : Type 1} [Category.{0} C] (F H : C ⥤ P.Grothendieck)
    (R : C → B) (l : ∀ x, R x ⟶ R x)
    (τ : F ⋙ Pseudofunctor.Grothendieck.map a ⟶ H ⋙ Pseudofunctor.Grothendieck.map a)
    (hτ : ∀ x, (Pseudofunctor.Grothendieck.forget Q).IsHomLift (l x) (τ.app x)) :
    ∃ t : F ⟶ H, ∀ x, (Pseudofunctor.Grothendieck.forget P).IsHomLift (l x) (t.app x) := by
  have : (Pseudofunctor.Grothendieck.map a).Full := ha.1
  have : (Pseudofunctor.Grothendieck.map a).Faithful := ha.2
  refine ⟨{ app := fun x => (Pseudofunctor.Grothendieck.map a).preimage (τ.app x)
            naturality := ?_ }, ?_⟩
  · intro x y f
    apply CategoryTheory.Functor.Faithful.map_injective
      (F := Pseudofunctor.Grothendieck.map a)
    simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_preimage]
    exact τ.naturality f
  · intro x
    have : (Pseudofunctor.Grothendieck.forget Q).IsHomLift (l x) (τ.app x) := hτ x
    have haP : (Pseudofunctor.Grothendieck.forget P).obj (F.obj x) = R x := by
      have h := CategoryTheory.IsHomLift.domain_eq
        (Pseudofunctor.Grothendieck.forget Q) (l x) (τ.app x)
      simpa only [Pseudofunctor.Grothendieck.forget_obj, CategoryTheory.Functor.comp_obj,
        Pseudofunctor.Grothendieck.map_obj_base] using h
    have hbP : (Pseudofunctor.Grothendieck.forget P).obj (H.obj x) = R x := by
      have h := CategoryTheory.IsHomLift.codomain_eq
        (Pseudofunctor.Grothendieck.forget Q) (l x) (τ.app x)
      simpa only [Pseudofunctor.Grothendieck.forget_obj, CategoryTheory.Functor.comp_obj,
        Pseudofunctor.Grothendieck.map_obj_base] using h
    refine CategoryTheory.IsHomLift.of_commsq (Pseudofunctor.Grothendieck.forget P) (l x)
      ((Pseudofunctor.Grothendieck.map a).preimage (τ.app x)) haP hbP ?_
    have ht : ((Pseudofunctor.Grothendieck.map a).preimage (τ.app x)).base
        = (τ.app x).base := by
      have h := congrArg (fun φ : (Pseudofunctor.Grothendieck.map a).obj (F.obj x) ⟶
          (Pseudofunctor.Grothendieck.map a).obj (H.obj x) => φ.base)
        (CategoryTheory.Functor.map_preimage (Pseudofunctor.Grothendieck.map a) (τ.app x))
      simpa only [Pseudofunctor.Grothendieck.map_map_base] using h
    have hcomm := (CategoryTheory.IsHomLift.commSq
      (Pseudofunctor.Grothendieck.forget Q) (l x) (τ.app x)).w
    simp only [Pseudofunctor.Grothendieck.forget_map, CategoryTheory.Functor.comp_obj] at hcomm
    simp only [Pseudofunctor.Grothendieck.forget_map]
    rw [ht]
    exact hcomm

end HodgeAtoms
