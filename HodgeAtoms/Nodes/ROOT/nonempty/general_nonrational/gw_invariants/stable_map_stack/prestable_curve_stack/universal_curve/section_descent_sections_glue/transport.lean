module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Sites.Descent.DescentData

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w z t

/-- A componentwise description of one descent datum transports its comparison
isomorphisms to a second datum, preserving the transition squares. -/
@[blueprint "descent_iso_transport_transitions"]
theorem descentIso_transportTransitions {C : Type u} [Category.{v} C]
    {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, z}} {ι : Type t}
    {S : C} {U : ι → C} {p : ∀ i, U i ⟶ S} {E B : F.DescentData p} (e : E ≅ B)
    (A : ∀ i, F.obj ⟨op (U i)⟩)
    (m : ∀ ⦃T : C⦄ (q : T ⟶ S) ⦃i j : ι⦄ (f : T ⟶ U i) (g : T ⟶ U j),
      f ≫ p i = q → g ≫ p j = q →
        ((F.map f.op.toLoc).toFunctor.obj (A i) ⟶ (F.map g.op.toLoc).toFunctor.obj (A j)))
    (hA : ∀ i, E.obj i = A i)
    (hm : ∀ ⦃T : C⦄ (q : T ⟶ S) ⦃i j : ι⦄ (f : T ⟶ U i) (g : T ⟶ U j)
      (hf : f ≫ p i = q) (hg : g ≫ p j = q), HEq (E.hom q f g hf hg) (m q f g hf hg)) :
    ∃ φ : ∀ i, A i ≅ B.obj i,
      (∀ i, (φ i).hom = eqToHom (hA i).symm ≫ e.hom.hom i) ∧
      ∀ ⦃T : C⦄ (q : T ⟶ S) ⦃i j : ι⦄ (f : T ⟶ U i) (g : T ⟶ U j)
        (hf : f ≫ p i = q) (hg : g ≫ p j = q),
        (F.map f.op.toLoc).toFunctor.map (φ i).hom ≫ B.hom q f g hf hg =
          m q f g hf hg ≫ (F.map g.op.toLoc).toFunctor.map (φ j).hom := by
  have h : E.obj = A := funext hA
  subst A
  refine ⟨Pseudofunctor.DescentData.isoApp e, ?_, ?_⟩
  · intro i
    simp only [Pseudofunctor.DescentData.isoApp_hom, eqToHom_refl, Category.id_comp]
  · intro T q i j f g hf hg
    rw [← eq_of_heq (hm q f g hf hg)]
    exact Pseudofunctor.DescentData.isoApp_hom_comm e q f g hf hg

end HodgeAtoms.Stack
