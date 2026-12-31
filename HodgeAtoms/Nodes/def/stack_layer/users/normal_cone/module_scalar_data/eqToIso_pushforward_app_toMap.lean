module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor.api
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic

/-!
# Evaluating the isomorphism between equal push-forward functors

For a site `(C, J)`, a chain map `φ = (φ₀, φ₁)` from `d : A ⟶ B` to `d' : A' ⟶ B'` of sheaves of
abelian groups and its push-forward functor `h(φ) : [B/A] ⥤ [B'/A']`, equal chain maps give equal
push-forward functors. This file evaluates the resulting isomorphism `eqToIso` on a canonical
generator `[p, 0]` of the push-forward of an object `x`, and shows it sends that generator to the
generator of the other push-forward.
-/

public section

open CategoryTheory Opposite

universe w v u

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}

/-- Evaluating the `eqToIso` between equal quotient-object pushforward functors on canonical
torsor pushforward generators yields the corresponding pushforward generator. -/
lemma eqToIso_pushforward_app_toMap {φ₀ ψ₀ : A ⟶ A'} {φ₁ ψ₁ : B ⟶ B'}
    (h₀ : φ₀ = ψ₀) (h₁ : φ₁ = ψ₁)
    (cφ : d ≫ φ₁ = φ₀ ≫ d') (cψ : d ≫ ψ₁ = ψ₀ ≫ d')
    (heq : QuotientObject.pushforward (J := J) φ₀ φ₁ cφ =
      QuotientObject.pushforward (J := J) ψ₀ ψ₁ cψ)
    (x : QuotientObject J A B d) (W : C) (p : x.torsor.sheaf.obj.obj (op W)) :
    ((eqToIso heq).hom.app x).toIso.hom.hom.hom.app (op W)
        ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app (op W) p) =
      (x.torsor.toMap ((abelianSheafToGrpSheaf J).map ψ₀)).hom.app (op W) p := by
  subst h₀
  subst h₁
  rfl

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
