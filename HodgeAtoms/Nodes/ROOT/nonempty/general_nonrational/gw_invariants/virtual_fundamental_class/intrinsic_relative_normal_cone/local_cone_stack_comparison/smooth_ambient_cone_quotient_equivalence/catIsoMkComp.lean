module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_comp_ext
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

public section

open CategoryTheory Bicategory

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

/-- Componentwise composition for the natural isomorphisms used to construct a strong
transformation of category-valued pseudofunctors. -/
lemma catIsoMk_comp {C : Type*} [Category* C]
    (F G : LocallyDiscrete C ⥤ᵖ Cat.{0, 1})
    (a : ∀ V, F.obj V ⥤ G.obj V)
    (μ : ∀ {V W} (f : V ⟶ W), (F.map f).toFunctor ⋙ a W ≅ a V ⋙ (G.map f).toFunctor)
    {V W U : LocallyDiscrete C} (f : V ⟶ W) (g : W ⟶ U)
    (h : ∀ x : F.obj V,
      (μ (f ≫ g)).hom.app x ≫ (G.mapComp f g).hom.toNatTrans.app ((a V).obj x) =
        (a U).map ((F.mapComp f g).hom.toNatTrans.app x) ≫
          (μ g).hom.app ((F.map f).toFunctor.obj x) ≫
          (G.map g).toFunctor.map ((μ f).hom.app x)) :
    (Cat.Hom.isoMk (μ (f ≫ g))).hom ≫ (a V).toCatHom ◁ (G.mapComp f g).hom =
      (F.mapComp f g).hom ▷ (a U).toCatHom ≫
        (Bicategory.associator (F.map f) (F.map g) (a U).toCatHom).hom ≫
        F.map f ◁ (Cat.Hom.isoMk (μ g)).hom ≫
        (Bicategory.associator (F.map f) (a W).toCatHom (G.map g)).inv ≫
        (Cat.Hom.isoMk (μ f)).hom ▷ G.map g ≫
        (Bicategory.associator (a V).toCatHom (G.map f) (G.map g)).hom := by
  exact cat_strongTrans_nat_comp_ext (k₁ := F.map f) (k₂ := F.map g) (k₁₂ := F.map (f ≫ g))
    (h₁ := G.map f) (h₂ := G.map g) (h₁₂ := G.map (f ≫ g))
    (f₀ := (a V).toCatHom) (f₁ := (a W).toCatHom) (f₂ := (a U).toCatHom)
    (Cat.Hom.isoMk (μ (f ≫ g))).hom (Cat.Hom.isoMk (μ f)).hom (Cat.Hom.isoMk (μ g)).hom
    (F.mapComp f g).hom (G.mapComp f g).hom h

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
