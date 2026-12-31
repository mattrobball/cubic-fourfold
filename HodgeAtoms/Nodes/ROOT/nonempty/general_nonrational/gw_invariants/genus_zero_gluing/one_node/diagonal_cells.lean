module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_diagonal

import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- If `p` is lifted along `π₁` to `p₁` and then along `π₂` to `p₂`, and `g` followed by `p₂` factors as `p'`
followed by `f`, then `g` followed by `p` is `p'` followed by `f`, `π₂` and `π₁`. -/
theorem nonempty_iso_of_lifts {C : Type*} [Bicategory C] {Q W D B₁ B₂ B' : C} {g : Q ⟶ W} {p : W ⟶ D}
    {p₁ : W ⟶ B₁} {π₁ : B₁ ⟶ D} {p₂ : W ⟶ B₂} {π₂ : B₂ ⟶ B₁} {p' : Q ⟶ B'} {f : B' ⟶ B₂}
    (e₁ : 𝟙 W ≫ p ≅ p₁ ≫ π₁) (e₂ : 𝟙 W ≫ p₁ ≅ p₂ ≫ π₂) (a : g ≫ p₂ ≅ p' ≫ f) :
    Nonempty (𝟙 Q ≫ (g ≫ p) ≅ p' ≫ (f ≫ (π₂ ≫ π₁))) :=
  ⟨λ_ _ ≪≫ Bicategory.whiskerLeftIso g ((λ_ p).symm ≪≫ e₁ ≪≫
      Bicategory.whiskerRightIso ((λ_ p₁).symm ≪≫ e₂) π₁ ≪≫ α_ p₂ π₂ π₁) ≪≫
    (α_ g p₂ (π₂ ≫ π₁)).symm ≪≫ Bicategory.whiskerRightIso a (π₂ ≫ π₁) ≪≫ α_ p' f (π₂ ≫ π₁)⟩

/-- Isomorphic maps become equal after composition with a map to a scheme. -/
theorem vcomp_schemeStack_eq_of_iso {X B T : StackInGroupoids.{0}} {S : Scheme.{0}}
    (a : StackInGroupoids.Hom X B) (b : StackInGroupoids.Hom B T) (a' : StackInGroupoids.Hom X T)
    (e : ((𝟙 X.toSchPseudofunctor : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≫ a' :
      X.toSchPseudofunctor ⟶ T.toSchPseudofunctor) ≅ a ≫ b)
    (c : StackInGroupoids.Hom T (schemeStack S)) :
    (a.vcomp b).vcomp c = a'.vcomp c :=
  hom_schemeStack_eq_of_iso 
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (e.symm ≪≫ Bicategory.leftUnitor (B := SchPseudofunctor.{0}) a') c)

/-- The square of a scheme over the base. -/
local notation "sq(" Y ")" => Over.mk (pullback.fst (Over.hom Y) (Over.hom Y) ≫ Over.hom Y)

/-- A map to `Y × Y` whose components are those of a map through `B₂ = B₁ × Y` factors through `B₂`. -/
theorem left_eq_vcomp_of_components {S : Scheme.{0}} {Y : Over S} {W B₁ B₂ : StackOver S}
    (test : StackOver.Hom W (schemeOverStack sq(Y)))
    (v₁ : StackOver.Hom B₁ (schemeOverStack Y)) (π₂ : StackOver.Hom B₂ B₁)
    (v₂ : StackOver.Hom B₂ (schemeOverStack Y)) (p₁ : StackOver.Hom W B₁) (p₂ : StackOver.Hom W B₂)
    (e₂ : ((𝟙 W.X.toSchPseudofunctor : W.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor) ≫ p₁.left :
      W.X.toSchPseudofunctor ⟶ B₁.X.toSchPseudofunctor) ≅ p₂.left ≫ π₂.left)
    (k₁ : p₁.left.vcomp v₁.left = test.left.vcomp (schemeStackMap (pullback.fst Y.hom Y.hom)))
    (k₂ : p₂.left.vcomp v₂.left = test.left.vcomp (schemeStackMap (pullback.snd Y.hom Y.hom)))
    (t : StackOver.Hom B₂ (schemeOverStack sq(Y)))
    (ht₁ : t.left.vcomp (schemeStackMap (pullback.fst Y.hom Y.hom)) = π₂.left.vcomp v₁.left)
    (ht₂ : t.left.vcomp (schemeStackMap (pullback.snd Y.hom Y.hom)) = v₂.left) :
    test.left = p₂.left.vcomp t.left := by
  obtain ⟨T₁, T₂, hT₁, hT₂⟩ := exists_components test
  obtain ⟨s, -, hs⟩ := existsUnique_hom_square T₁ T₂
  let t' : StackOver.Hom W (schemeOverStack sq(Y)) :=
    @CategoryStruct.comp _ _ W.toOver B₂.toOver (schemeOverStack sq(Y)).toOver p₂ t
  have h₁ : (p₂.left.vcomp t.left).vcomp (schemeStackMap (pullback.fst Y.hom Y.hom)) = T₁.left := by
    rw [← vcomp_assoc_schemeStack, ht₁, vcomp_assoc_schemeStack,
      vcomp_schemeStack_eq_of_iso p₂.left π₂.left p₁.left e₂ v₁.left, k₁, hT₁]
  have h₂ : (p₂.left.vcomp t.left).vcomp (schemeStackMap (pullback.snd Y.hom Y.hom)) = T₂.left := by
    rw [← vcomp_assoc_schemeStack, ht₂, k₂, hT₂]
  have ht' : t'.left = p₂.left.vcomp t.left := rfl
  rw [← ht'] at h₁ h₂ ⊢
  exact congrArg CommaMorphism.left ((hs test ⟨hT₁, hT₂⟩).trans (hs t' ⟨h₁, h₂⟩).symm)

end HodgeAtoms.Stack
