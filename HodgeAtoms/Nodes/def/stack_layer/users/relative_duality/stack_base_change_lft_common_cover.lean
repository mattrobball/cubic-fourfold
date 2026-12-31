module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_lft_good_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_lft_atlas_transfer

/-! # A common smooth cover through a finite-type presentation

Given one smooth-atlas presentation of `X ×_S ?` over an atlas `V` of `S` with structure
morphism locally of finite type, and an arbitrary smooth atlas `A'` of the base change
`X ×_S T` for a scheme `T` over `S`: there is a smooth surjective morphism from a scheme `W`
to `A'.U` through which the structure morphism `A'.U → T` is locally of finite type.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A smooth surjective cover of the atlas scheme through which the structure morphism to
the base is locally of finite type. -/
@[blueprint "stack_base_change_lft_common_cover"]
theorem stack_base_change_lft_common_cover
    {X S : StackInGroupoids.{u}} (p : StackInGroupoids.Hom X S)
    (hPresentation :
      ∃ (V : SmoothAtlas S.toSchPseudofunctor)
        (A : SmoothAtlas (twoFibreProductStack p V.map).toSchPseudofunctor),
        LocallyOfFiniteType
          ((⟨twoFibreProductStack p V.map,
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map⟩ : StackOver V.U).atlasStr A))
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) S)
    (A' : SmoothAtlas (twoFibreProductStack p t).toSchPseudofunctor) :
    ∃ (W : Scheme.{u}) (w' : W ⟶ A'.U),
      Smooth w' ∧ Surjective w' ∧
        LocallyOfFiniteType
          (w' ≫ (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t⟩ : StackOver T).atlasStr
            A') := by
  obtain ⟨A₀, hA₀_lft⟩ := stack_base_change_lft_good_atlas p hPresentation t
  exact stack_lft_atlas_transfer
    (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t⟩ : StackOver T)
    A₀ A' hA₀_lft

end HodgeAtoms.Stack
