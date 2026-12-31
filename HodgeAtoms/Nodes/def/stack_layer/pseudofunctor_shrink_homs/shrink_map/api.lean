module

public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs.shrink_map
import all HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs.shrink_map

/-!
# Components of the map between shrunk pseudofunctors
-/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

universe w v u w₁ v₁ u₁

namespace HodgeAtoms.Stack

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {F G : B ⥤ᵖ Cat.{v, u}}
  [∀ b, LocallySmall.{w} (F.obj b)] [∀ b, LocallySmall.{w} (G.obj b)] (α : F ⟶ G)

/-- On values, the induced map after shrinking is the given map followed by shrinking. -/
theorem shrinkHomsMap_functor_comp (b : B) :
    ShrinkHoms.functor.{w} (F.obj b) ⋙ ((Pseudofunctor.shrinkHomsMap.{w} α).app b).toFunctor =
      (α.app b).toFunctor ⋙ ShrinkHoms.functor.{w} (G.obj b) :=
  Functor.ext (fun _ => rfl) (fun x y f => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact congrArg (fun k => (ShrinkHoms.functor.{w} (G.obj b)).map ((α.app b).toFunctor.map k))
      (shrinkHoms_inverse_map_functor_map f))

/-- The naturality isomorphisms of the induced map are the shrunk naturality isomorphisms. -/
theorem shrinkHomsMap_naturality_hom_app {b c : B} (f : b ⟶ c) (x : F.obj b) :
    ∃ h₁ h₂, ((Pseudofunctor.shrinkHomsMap.{w} α).naturality f).hom.toNatTrans.app
        ((ShrinkHoms.functor.{w} (F.obj b)).obj x) =
      eqToHom h₁ ≫ (ShrinkHoms.functor.{w} (G.obj c)).map
        ((α.naturality f).hom.toNatTrans.app x) ≫ eqToHom h₂ :=
  ⟨rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

/-- The induced map is an equivalence on values where the given map is one. -/
theorem shrinkHomsMap_app_isEquivalence (b : B) (h : (α.app b).toFunctor.IsEquivalence) :
    ((Pseudofunctor.shrinkHomsMap.{w} α).app b).toFunctor.IsEquivalence :=
  inferInstanceAs (ShrinkHoms.inverse.{w} (F.obj b) ⋙ (α.app b).toFunctor ⋙
    ShrinkHoms.functor.{w} (G.obj b)).IsEquivalence

end HodgeAtoms.Stack
