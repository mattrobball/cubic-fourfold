module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.CategoryTheory.Yoneda

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v

/-- Glue local lifts of the arrows of a presieve through a presheaf over its base.
Separatedness of the representable suffices for the result to split the projection. -/
@[blueprint "yoneda_glue_over_representable"]
theorem yoneda_glue_over_representable {C : Type u} [Category.{v} C] {S : C}
    (R : Presieve S) (P : Cᵒᵖ ⥤ Type v) (π : P ⟶ yoneda.obj S)
    (a : ∀ i : R.category, yoneda.obj i.obj.left ⟶ P)
    (ha : ∀ i, a i ≫ π = yoneda.map i.obj.hom)
    (hmatch : ∀ {T : C} (i j : R.category) (f : T ⟶ i.obj.left) (g : T ⟶ j.obj.left),
      f ≫ i.obj.hom = g ≫ j.obj.hom → yoneda.map f ≫ a i = yoneda.map g ≫ a j)
    (hP : Presieve.IsSheafFor P R) (hS : Presieve.IsSeparatedFor (yoneda.obj S) R) :
    ∃ σ : yoneda.obj S ⟶ P, σ ≫ π = 𝟙 _ ∧
      ∀ i : R.category, yoneda.map i.obj.hom ≫ σ = a i := by
  let x : Presieve.FamilyOfElements P R :=
    fun _ f hf => yonedaEquiv (a ⟨Over.mk f, hf⟩)
  have hx : x.Compatible := by
    intro U V T f g u v hu hv h
    dsimp only [x]
    rw [yonedaEquiv_naturality, yonedaEquiv_naturality]
    exact congrArg yonedaEquiv (hmatch ⟨Over.mk u, hu⟩ ⟨Over.mk v, hv⟩ f g h)
  obtain ⟨z, hz, -⟩ := hP x hx
  let σ : yoneda.obj S ⟶ P := yonedaEquiv.symm z
  have hσ (i : R.category) : yoneda.map i.obj.hom ≫ σ = a i := by
    apply yonedaEquiv.injective
    rw [← yonedaEquiv_naturality]
    simp only [σ, Equiv.apply_symm_apply]
    exact hz i.obj.hom i.property
  -- The glued arrow is over S by separatedness of its representable presheaf.
  have hsplit : σ ≫ π = 𝟙 _ := by
    apply yonedaEquiv.injective
    refine hS.ext fun T f hf => ?_
    rw [yonedaEquiv_naturality, yonedaEquiv_naturality, ← Category.assoc, Category.comp_id]
    exact congrArg yonedaEquiv
      ((congrArg (· ≫ π) (hσ ⟨Over.mk f, hf⟩)).trans (ha ⟨Over.mk f, hf⟩))
  exact ⟨σ, hsplit, hσ⟩

end HodgeAtoms.Stack
