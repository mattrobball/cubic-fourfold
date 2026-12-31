module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.scalar_section_on_test
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits Bicategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open HodgeAtoms.Cones CategoricalPullback
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack



attribute [local instance] CategoryTheory.uliftCategory

/-! ### Generic morphism of 2-fibre products over a discrete-fibre target -/

section TwoFibreProductFun

variable {C : Type*} [Category* C]
  {F₁ G₁ H₁ F₂ G₂ H₂ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}}
  {f₁ : F₁ ⟶ G₁} {g₁ : H₁ ⟶ G₁} {f₂ : F₂ ⟶ G₂} {g₂ : H₂ ⟶ G₂}
  (α : F₁ ⟶ F₂) (β : G₁ ⟶ G₂) (γ : H₁ ⟶ H₂)
  (eF : α ≫ f₂ ≅ f₁ ≫ β) (eH : γ ≫ g₂ ≅ g₁ ≫ β)
  (hSub : ∀ (V : LocallyDiscrete Cᵒᵖ) (a b : G₂.obj V) (u v : a ⟶ b), u = v)




end TwoFibreProductFun

/-! ### Base change on `a1OfX` and `actionDomain` -/







lemma scalarSectionOnTest_map_snd {S : Scheme.{0}} {X Z : StackInGroupoids.{0}}
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S))
    (T : Scheme.{0}) (s : Γ(T, ⊤)) {z₁ z₂ : Z.toSchPseudofunctor.obj ⟨op T⟩} (u : z₁ ⟶ z₂) :
    ((scalarSectionOnTest πZ πX T s).map u).snd = u := rfl


lemma twoFibreProductMap_map_snd {C : Type*} [Category* C]
    {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}} (f : F ⟶ G) (g : H ⟶ G)
    {V V' : LocallyDiscrete Cᵒᵖ} (u : V ⟶ V')
    {x y : (TauCeti.Stack.twoFiberProduct f g).obj V} (k : x ⟶ y) :
    (((TauCeti.Stack.twoFiberProduct f g).map u).toFunctor.map k).snd = (H.map u).toFunctor.map k.snd := rfl



universe u


/-! ### Pullback of a `RelativeConePointedActionData` along `r : W ⟶ T` -/

section PullbackAction




























end PullbackAction

end HodgeAtoms.Stack
