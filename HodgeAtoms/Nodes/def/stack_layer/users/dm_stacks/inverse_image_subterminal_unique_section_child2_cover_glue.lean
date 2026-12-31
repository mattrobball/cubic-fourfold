module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Sheaf

public section

open CategoryTheory Opposite

universe u v w

namespace HodgeAtoms.Stack

/-- Local sections of a subterminal sheaf on a covering sieve glue to a section. -/
@[blueprint "inverse_image_subterminal_unique_section_child2_cover_glue"]
theorem sheafNonempty_of_coveringSieve {C : Type u} [Category.{v, u} C]
    {J : GrothendieckTopology C} (F : Sheaf J (Type w)) (W : C)
    (hF : ∀ V : C, Subsingleton ((F.obj).obj (op V)))
    (S : Sieve W) (hS : S ∈ J W)
    (hLocal : ∀ ⦃V : C⦄ (f : V ⟶ W), S.arrows f →
      Nonempty ((F.obj).obj (op V))) :
    Nonempty ((F.obj).obj (op W)) := by
  classical
  let cover : J.Cover W := ⟨S, hS⟩
  let x : ∀ I : cover.Arrow, PUnit.{w + 1} ⟶ (F.obj).obj (op I.Y) :=
    fun I => TypeCat.ofHom fun _ => Classical.choice (hLocal I.f I.hf)
  have hx : ∀ ⦃I₁ I₂ : cover.Arrow⦄ (r : I₁.Relation I₂),
      x I₁ ≫ (F.obj).map r.g₁.op = x I₂ ≫ (F.obj).map r.g₂.op := by
    intro I₁ I₂ r
    haveI := hF r.Z
    ext p
    exact Subsingleton.elim _ _
  let t := F.property.amalgamate cover x hx
  exact ⟨t PUnit.unit⟩

end HodgeAtoms.Stack
