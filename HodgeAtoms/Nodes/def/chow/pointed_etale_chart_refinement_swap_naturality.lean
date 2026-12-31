module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.def.stack_layer.scheme_stack
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Natural isomorphism commuting `TauCeti.Stack.twoFiberProduct.map` with the component-swapping functor
`TauCeti.Stack.twoFiberProduct.swap`, componentwise the identity on both projections. -/
@[blueprint "pointed_etale_chart_refinement_swap_naturality"]
theorem pointedEtaleChartRefinementSwapNaturality {X : StackInGroupoids.{u}}
    {U V : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack U) X)
    (q : StackInGroupoids.Hom (schemeStack V) X)
    {b₀ b₁' : Scheme.{u}ᵒᵖ} (u : b₀ ⟶ b₁') :
    ∃ e : TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p q u ⋙
        ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} p q).app ⟨b₁'⟩).toFunctor ≅
      ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} p q).app ⟨b₀⟩).toFunctor ⋙
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q p u,
      ∀ c, (e.hom.app c).fst = 𝟙 _ ∧ (e.hom.app c).snd = 𝟙 _ := by
  let σ := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} p q
  have single (S : Scheme.{u}) {x y : (schemeStack S).toSchPseudofunctor.obj ⟨b₁'⟩}
      (a b : x ⟶ y) : a = b :=
    @Subsingleton.elim _
      (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
        (yoneda.obj S) (T := b₁'.unop) x y) a b
  exact ⟨Cat.Hom.toNatIso (σ.naturality u.toLoc), fun _ => ⟨single V _ _, single U _ _⟩⟩

end HodgeAtoms.Stack
