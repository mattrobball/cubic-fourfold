module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver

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






lemma scalarSectionOnTest_obj_snd {S : Scheme.{0}} {X Z : StackInGroupoids.{0}}
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S))
    (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : Z.toSchPseudofunctor.obj ⟨op T⟩) :
    ((scalarSectionOnTest πZ πX T s).obj z).snd = z := rfl






universe u


/-! ### Pullback of a `RelativeConePointedActionData` along `r : W ⟶ T` -/

section PullbackAction

variable {T W : Scheme.{0}} (r : W ⟶ T)
  {F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
  (A : RelativeConePointedActionData F)


















lemma liftNatIsoOfFaithful_map {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (π : D ⥤ E) [π.Faithful] (F₁ F₂ : C ⥤ D)
    (liftIso : ∀ x : C, (π.obj (F₁.obj x) ≅ π.obj (F₂.obj x)) → (F₁.obj x ≅ F₂.obj x))
    (hLift : ∀ x e, π.map (liftIso x e).hom = e.hom)
    (e : F₁ ⋙ π ≅ F₂ ⋙ π) (x : C) :
    π.map ((liftNatIsoOfFaithful π F₁ F₂ liftIso hLift e).hom.app x) = e.hom.app x :=
  hLift x (e.app x)









end PullbackAction

end HodgeAtoms.Stack
