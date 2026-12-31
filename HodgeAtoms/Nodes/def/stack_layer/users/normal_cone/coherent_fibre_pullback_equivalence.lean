module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherent_fibre_pullback_equivalence.pointwise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherent_fibre_pullback_equivalence.pointwise_ess_surj
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- The pullback of the base maps of two space representations represents the iterated test
fibre, compatibly with its projection to the test scheme. -/
@[blueprint "coherent_fibre_pullback_equivalence"]
theorem coherentFibrePullbackEquivalence
    {F₁ G₁ F₂ G₂ : SchPseudofunctor.{u}}
    (f₁ : F₁.StrongTrans G₁) (f₂ : F₂.StrongTrans G₂)
    {T : Scheme.{u}}
    (t₁ : (schemeStack T).toSchPseudofunctor.StrongTrans G₁)
    (t₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G₂)
    (R₁ : SpaceRep f₁ t₁) (R₂ : SpaceRep f₂ t₂)
    (S : SchemePresheaf.{u}) (p₁ : S ⟶ R₁.space) (p₂ : S ⟶ R₂.space)
    (hPullback : IsPullback p₁ p₂ R₁.toBase R₂.toBase) :
    ∃ E : Bicategory.Equivalence (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} S)
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ t₂)),
      Nonempty (E.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ t₂) ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁ ≅
        HodgeAtoms.Stack.ofPresheafHom
          (p₁ ≫ R₁.toBase)) := by
  let A := CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} S
  let B := TauCeti.Stack.twoFiberProduct.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ t₂)
  let q := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ t₂) ≫
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁
  let j := HodgeAtoms.Stack.ofPresheafHom
    (p₁ ≫ R₁.toBase)
  let a := HodgeAtoms.Stack.ofPresheafHom p₁ ≫
    R₁.bicategoricalEquivalence.hom
  let b := HodgeAtoms.Stack.ofPresheafHom p₂ ≫
    R₂.bicategoricalEquivalence.hom
  have hcomp₁ : CategoryStruct.comp (obj := SchPseudofunctor.{u}) (HodgeAtoms.Stack.ofPresheafHom p₁)
      (HodgeAtoms.Stack.ofPresheafHom R₁.toBase) ≅
        HodgeAtoms.Stack.ofPresheafHom (p₁ ≫ R₁.toBase) :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp p₁ R₁.toBase).symm
  have hcomp₂ : CategoryStruct.comp (obj := SchPseudofunctor.{u}) (HodgeAtoms.Stack.ofPresheafHom p₂)
      (HodgeAtoms.Stack.ofPresheafHom R₂.toBase) ≅
        HodgeAtoms.Stack.ofPresheafHom (p₂ ≫ R₂.toBase) :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp p₂ R₂.toBase).symm
  have hAssoc₁ : a ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁ ≅
      (HodgeAtoms.Stack.ofPresheafHom p₁) ≫
        (R₁.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁) :=
    α_ _ _ _
  have hAssoc₂ : b ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ t₂ ≅
      (HodgeAtoms.Stack.ofPresheafHom p₂) ≫
        (R₂.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ t₂) :=
    α_ _ _ _
  have i₁ : a ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁ ≅
      HodgeAtoms.Stack.ofPresheafHom (p₁ ≫ R₁.toBase) :=
    hAssoc₁ ≪≫
      Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom p₁)
        R₁.bicategoricalEquivalenceToBase ≪≫ hcomp₁
  have i₂ : b ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ t₂ ≅
      HodgeAtoms.Stack.ofPresheafHom (p₂ ≫ R₂.toBase) :=
    hAssoc₂ ≪≫
      Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom p₂)
        R₂.bicategoricalEquivalenceToBase ≪≫ hcomp₂
  have hBase : p₁ ≫ R₁.toBase = p₂ ≫ R₂.toBase := hPullback.w
  let θ : a ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁ ≅
      b ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ t₂ :=
    i₁ ≪≫ eqToIso (congrArg
      (fun k => HodgeAtoms.Stack.ofPresheafHom k) hBase) ≪≫ i₂.symm
  obtain ⟨c, e₁, e₂, hCoherence⟩ :=
    (twoFibreProduct_universal.{u, u + 1, u, u + 1}
      (C := Scheme.{u})
      (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} f₁ t₁)
      (G := (schemeStack T).toSchPseudofunctor)
      (H := TauCeti.Stack.twoFiberProduct.{u + 1, u} f₂ t₂)
      (f := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁)
      (g := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ t₂)
      (K := A)).1 a b θ
  have hFullyFaithful : ∀ b, (c.app b).toFunctor.FullyFaithful :=
    fun x => Classical.choice (coherentFibrePullbackComponentFullyFaithful
      f₁ f₂ t₁ t₂ R₁ R₂ S p₁ p₂ hPullback a rfl b rfl θ c e₁ e₂ hCoherence x)
  have hEssSurj : ∀ b, (c.app b).toFunctor.EssSurj :=
    fun x => Classical.choice (coherentFibrePullbackComponentEssSurj
      f₁ f₂ t₁ t₂ R₁ R₂ S p₁ p₂ hPullback a rfl b rfl θ c e₁ e₂ hCoherence x)
  have hc : ∀ b, (c.app b).toFunctor.IsEquivalence := by
    intro b
    letI : (c.app b).toFunctor.Full := (hFullyFaithful b).full
    letI : (c.app b).toFunctor.Faithful := (hFullyFaithful b).faithful
    letI : (c.app b).toFunctor.EssSurj := hEssSurj b
    exact {}
  letI : ∀ b, (c.app b).toFunctor.IsEquivalence := hc
  let E : Bicategory.Equivalence A B := c.equivalenceOfIsEquivalence
  have hq : c ≫ q ≅ j :=
    (α_ c (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ t₂))
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁)).symm ≪≫
      Bicategory.whiskerRightIso e₁ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁) ≪≫ i₁
  refine ⟨E, ?_⟩
  exact ⟨by simpa [E, q, j] using hq⟩

end HodgeAtoms.Stack
