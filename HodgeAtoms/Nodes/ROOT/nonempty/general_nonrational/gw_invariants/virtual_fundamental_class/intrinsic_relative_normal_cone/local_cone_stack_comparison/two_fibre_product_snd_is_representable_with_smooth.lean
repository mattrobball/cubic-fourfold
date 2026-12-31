module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.snd_comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack


universe u c d

set_option backward.isDefEq.respectTransparency false in
/-- For fppf stacks in groupoids, the second projection of a 2-fibre product inherits
representability with property `P` from the first morphism of the cospan. -/
@[blueprint "two_fibre_product_snd_is_representable_with_smooth"]
theorem twoFibreProductSnd_isRepresentableWith {X S H : StackInGroupoids.{u}}
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : H.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {P : BaseHomProperty.{u}} (hf : IsRepresentableWith P f) :
    IsRepresentableWith P (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) := by
  let Z : StackInGroupoids.{u} := twoFibreProductStack f g
  let πH : Z.toSchPseudofunctor ⟶ H.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
  change IsRepresentableWith P πH
  refine ⟨Z.isGroupoid, H.isGroupoid, ?_⟩
  · intro T t
    obtain ⟨R, hR⟩ := hf.2.2 T (t ≫ g)
    let F (b : Scheme.{u}ᵒᵖ) := twoFibreProductSndComparisonFunctor f g t b
    have hnatF : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (t ≫ g)).map u.toLoc).toFunctor ⋙ F b' ≅
          F b ⋙ ((TauCeti.Stack.twoFiberProduct.{u + 1, u} πH t).map u.toLoc).toFunctor :=
      twoFibreProductSndComparisonFunctor_naturality f g t
    let R' : SpaceRep πH t :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ F b
        isEquivalence := fun b => by
          let := R.isEquivalence b
          have : (F b).IsEquivalence :=
            twoFibreProductSndComparisonFunctor_isEquivalence f g t b
          exact Functor.isEquivalence_trans _ _
        naturality := fun {b b'} u =>
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (R.naturality u) (F b') ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (R.equiv b) (hnatF u) ≪≫
            (Functor.associator _ _ _).symm }
    have htoBase : R'.toBase = R.toBase := by
      ext b x
      show R'.toBase.app b x = R.toBase.app b x
      rw [SpaceRep.toBase_app R' b x, SpaceRep.toBase_app R b x]
      exact congrArg _ (twoFibreProductSndComparisonFunctor_obj_snd f g t b _)
    exact ⟨R', htoBase.symm ▸ hR⟩

end HodgeAtoms.Stack
