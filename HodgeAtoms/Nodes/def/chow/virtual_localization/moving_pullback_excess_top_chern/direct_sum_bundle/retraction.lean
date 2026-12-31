module

public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v₀ u₀

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
theorem totalStackPresheafMap_retraction
    {C : Type u₀} [Category.{v₀} C]
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    {F G : X.CoGrothendieckᵒᵖ ⥤ Type u} (i : F ⟶ G) (p : G ⟶ F)
    (h : ∀ y s, p.app y (i.app y s) = s) :
    Nonempty ((totalStackPresheafMap i ≫ totalStackPresheafMap p) ≅
      𝟙 (totalStack (Pseudofunctor.ofPresheaf.{u + 1} F))) := by
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun b => Cat.Hom.isoMk
    (NatIso.ofComponents (fun x => ?_) ?_)) ?_⟩
  · let z := ((totalStackPresheafMap p).app b).toFunctor.obj
      (((totalStackPresheafMap i).app b).toFunctor.obj x)
    have hz : z.fiber.down.as = x.fiber.down.as :=
      h (op ⟨b.as.unop, x.base⟩) x.fiber.down.as
    let R := (Pseudofunctor.CoGrothendieck.ι X b.as.unop).op ⋙ F
    have hid (s : R.obj (op x.base)) : s = R.map (𝟙 (op x.base)) s := by
      rw [R.map_id]
      rfl
    exact
      { hom := ⟨𝟙 x.base, Discrete.eqToHom (hz.trans (hid x.fiber.down.as))⟩
        inv := ⟨𝟙 x.base, Discrete.eqToHom (hz.symm.trans (hid z.fiber.down.as))⟩
        hom_inv_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id _) Discrete.hom_eq
        inv_hom_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id _) Discrete.hom_eq }
  · intro x y f
    exact Pseudofunctor.CoGrothendieck.Hom.ext _ _
      ((Category.comp_id f.base).trans (Category.id_comp f.base).symm) Discrete.hom_eq
  · intro a b f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ Discrete.hom_eq
    simp only [Cat.Hom₂.comp_app, Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Pseudofunctor.StrongTrans.id_naturality_hom_app]
    change 𝟙 _ ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ (X.map f).toFunctor.map (𝟙 x.base)
    simp only [Category.comp_id]
    exact ((Category.id_comp _).trans ((X.map f).toFunctor.map_id x.base)).symm

end HodgeAtoms.Stack
