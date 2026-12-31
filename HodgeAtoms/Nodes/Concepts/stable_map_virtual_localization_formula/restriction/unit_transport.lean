module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

/-!
# The unit law of a linearization, term by term

The unit law, as an equation between composites, is unchanged when its terms are replaced by equal
ones; the comparison of the pull-back along the identity depends only on the module.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- The two-term unit law, as an equation between composites in a category, is unchanged when all
objects and morphisms are replaced by equal ones, one by one. -/
theorem unitEquation_congr {C : Type*} [Category* C]
    {x a b c d e f x' a' b' c' d' e' f' : C}
    {k₁ : x ⟶ a} {k₂ : a ⟶ b} {k₃ : b ⟶ c} {k₄ : c ⟶ d} {k₅ : d ⟶ e} {k₆ : e ⟶ f} {k₇ : f ⟶ x}
    {k₁' : x' ⟶ a'} {k₂' : a' ⟶ b'} {k₃' : b' ⟶ c'} {k₄' : c' ⟶ d'} {k₅' : d' ⟶ e'}
    {k₆' : e' ⟶ f'} {k₇' : f' ⟶ x'}
    (h : k₁ ≫ k₂ ≫ k₃ ≫ k₄ ≫ k₅ ≫ k₆ ≫ k₇ = 𝟙 x)
    (hx : x = x') (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e')
    (hf : f = f') (h₁ : HEq k₁ k₁') (h₂ : HEq k₂ k₂') (h₃ : HEq k₃ k₃') (h₄ : HEq k₄ k₄')
    (h₅ : HEq k₅ k₅') (h₆ : HEq k₆ k₆') (h₇ : HEq k₇ k₇') :
    k₁' ≫ k₂' ≫ k₃' ≫ k₄' ≫ k₅' ≫ k₆' ≫ k₇' = 𝟙 x' := by
  subst hx ha hb hc hd he hf
  cases h₁
  cases h₂
  cases h₃
  cases h₄
  cases h₅
  cases h₆
  cases h₇
  exact h

/-- The comparison of the pull-back along the identity depends only on the module, up to equality. -/
theorem dmModulePullbackId_hom_app_heq {X : StackInGroupoids.{u}} {hX hX' : IsDeligneMumford X}
    {M M' : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (hM : HEq M M') :
    HEq ((dmModulePullbackId hX).hom.app M) ((dmModulePullbackId hX').hom.app M') := by
  cases hM
  rfl

/-- The same for the inverse of the comparison. -/
theorem dmModulePullbackId_inv_app_heq {X : StackInGroupoids.{u}} {hX hX' : IsDeligneMumford X}
    {M M' : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (hM : HEq M M') :
    HEq ((dmModulePullbackId hX).inv.app M) ((dmModulePullbackId hX').inv.app M') := by
  cases hM
  rfl

end HodgeAtoms
