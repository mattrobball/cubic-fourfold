module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans Bicategory

universe v₁ u₁ v u

namespace HodgeAtoms.Stack

variable {B : Type u₁} [Category.{v₁} B]
  {A E : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{v, u}}

/-- A map of stacks applied to the inclusion of a fibre arrow is the inclusion of its image. -/
theorem coGrothendieck_map_ι_map (γ : E ⟶ A) (b : B) {d d' : E.obj ⟨op b⟩} (g : d ⟶ d') :
    (CategoryTheory.Pseudofunctor.CoGrothendieck.map γ).map ((ι E b).map g) =
      (ι A b).map ((γ.app ⟨op b⟩).toFunctor.map g) := by
  refine CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  have h : (γ.naturality (𝟙 (⟨op b⟩ : LocallyDiscrete Bᵒᵖ))).hom.toNatTrans.app d' =
      (γ.app ⟨op b⟩).toFunctor.map ((E.mapId ⟨op b⟩).hom.toNatTrans.app d') ≫
        (A.mapId ⟨op b⟩).inv.toNatTrans.app ((γ.app ⟨op b⟩).toFunctor.obj d') := by
    simpa using congrArg (fun z => z.toNatTrans.app d')
      (Pseudofunctor.StrongTrans.naturality_id_hom γ ⟨op b⟩)
  change (γ.app ⟨op b⟩).toFunctor.map (g ≫ (E.mapId ⟨op b⟩).inv.toNatTrans.app d') ≫
      (γ.naturality (𝟙 (⟨op b⟩ : LocallyDiscrete Bᵒᵖ))).hom.toNatTrans.app d' =
    ((γ.app ⟨op b⟩).toFunctor.map g ≫
      (A.mapId ⟨op b⟩).inv.toNatTrans.app ((γ.app ⟨op b⟩).toFunctor.obj d')) ≫ eqToHom rfl
  have c : (γ.app ⟨op b⟩).toFunctor.map ((E.mapId ⟨op b⟩).inv.toNatTrans.app d') ≫
      (γ.app ⟨op b⟩).toFunctor.map ((E.mapId ⟨op b⟩).hom.toNatTrans.app d') = 𝟙 _ := by
    rw [← Functor.map_comp]
    simp
  rw [h, Functor.map_comp, Category.assoc, reassoc_of% c, eqToHom_refl, Category.comp_id]

end HodgeAtoms.Stack
