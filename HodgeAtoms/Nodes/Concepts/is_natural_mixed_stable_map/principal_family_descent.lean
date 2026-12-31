module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Groupoid
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Natural descent for families into the total category of a pseudofunctor with
groupoid fibres: pointwise comparisons over a compatible family of covers, together
with cancellation along those covers, assemble into a natural isomorphism. -/
theorem mixedStableFamilyIsoDescent
    (K : SchPseudofunctor.{0})
    [∀ V : Scheme.{0}, IsGroupoid (K.obj ⟨op V⟩)]
    {C : Type*} [Category* C] (F G : C ⥤ K.CoGrothendieck)
    (e : F ⋙ Pseudofunctor.CoGrothendieck.forget K ≅
      G ⋙ Pseudofunctor.CoGrothendieck.forget K)
    (D : C → C) (p : ∀ x, D x ⟶ x)
    (u : ∀ x, F.obj (D x) ⟶ G.obj (D x)) (hu : ∀ x, (u x).base = e.hom.app (D x))
    (lift : ∀ {x y} (f : x ⟶ y), ∃ m : D x ⟶ D y, m ≫ p y = p x ≫ f ∧
      F.map m ≫ u y = u x ≫ G.map m)
    (ex : ∀ x, ∃ t : F.obj x ⟶ G.obj x, t.base = e.hom.app x ∧
      F.map (p x) ≫ t = u x ≫ G.map (p x))
    (cancel : ∀ x y (f g : F.obj x ⟶ G.obj y), f.base = g.base →
      F.map (p x) ≫ f = F.map (p x) ≫ g → f = g) :
    ∃ t : F ≅ G, ∀ x, (t.hom.app x).base = e.hom.app x := by
  have nat {x y : C} (f : x ⟶ y) :
      (F.map f).base ≫ e.hom.app y = e.hom.app x ≫ (G.map f).base :=
    e.hom.naturality f
  choose t ht using ex
  have iso (x : C) : IsIso (t x) := by
    apply Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_of_isIso_base_of_isIso_fiber
    · rw [(ht x).1]
      infer_instance
    · exact IsGroupoid.all_isIso _
  refine ⟨NatIso.ofComponents (fun x => asIso (t x)) ?_, fun x => (ht x).1⟩
  intro x y f
  change F.map f ≫ t y = t x ≫ G.map f
  obtain ⟨m, hp, hm⟩ := lift f
  apply cancel x y (F.map f ≫ t y) (t x ≫ G.map f)
  · change (F.map f).base ≫ (t y).base = (t x).base ≫ (G.map f).base
    rw [(ht y).1, (ht x).1, nat]
  · rw [← Category.assoc, ← F.map_comp, ← hp, F.map_comp, Category.assoc, (ht y).2,
      ← Category.assoc, hm, Category.assoc, ← G.map_comp, hp, G.map_comp,
      ← Category.assoc (F.map (p x)), (ht x).2, Category.assoc]

end HodgeAtoms.Stack
