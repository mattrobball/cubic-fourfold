module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_unit
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_compositor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.associativity
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.units
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.whisker_left
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.whisker_right
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.homotopy_isomorphism

/-!
# Coherence of push-forward along chain maps

There are natural isomorphisms `ι : h(id) ≅ 𝟭` and `c : h(ψ ∘ φ) ≅ h(φ) ⋙ h(ψ)` between the
push-forward functors of the quotients `[B/A]` (`QuotientObject.pushforward`) satisfying the
associativity and unit laws of a pseudofunctor, compatible with the homotopy isomorphisms `θ`
under whiskering a homotopy by a chain map on either side, and given by the canonical formulas:
`ι⁻¹` sends `p` to `[p, 0]`, and `c⁻¹` sends `ν'' • [ν' • [p, 0], 0]` to `(ψ₀ ν' + ν'') • [p, 0]`.

This restates, on TauCeti's torsors, the project's old `two_term_complex_functoriality.coherence`
(there the push-forwards were presheaves of anti-equivariant maps and the formulas read
`ι⁻¹(p)(p) = 0` and `c⁻¹(t)(p) = ψ₀(s(p)) + t(s)`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]

/-- There are natural isomorphisms `ι : h(id) ≅ 𝟭` and `c : h(ψ ∘ φ) ≅ h(φ) ⋙ h(ψ)` satisfying the
associativity and unit laws of a pseudofunctor, compatible with `θ` under whiskering a homotopy by
a chain map on either side, with `ι⁻¹ p = [p, 0]` and
`c⁻¹ (ν'' • [ν' • [p, 0], 0]) = (ψ₀ ν' + ν'') • [p, 0]`. -/
@[blueprint "def.stack_layer.users.normal_cone.coherence"]
theorem QuotientObject.pushforward_coherence :
    ∃ (ι : ∀ {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B),
        QuotientObject.pushforward (J := J) (𝟙 A) (𝟙 B) (by simp : d ≫ 𝟙 B = 𝟙 A ≫ d) ≅
          𝟭 (QuotientObject J A B d))
      (c : ∀ {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}}
        {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
        (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
        (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'') (comm' : d' ≫ ψ₁ = ψ₀ ≫ d''),
        QuotientObject.pushforward (J := J) (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
            (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc]) ≅
          QuotientObject.pushforward φ₀ φ₁ comm ⋙ QuotientObject.pushforward ψ₀ ψ₁ comm'),
      (∀ {A B A' B' A'' B'' A''' B''' : Sheaf J AddCommGrpCat.{w}}
        {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''} {d''' : A''' ⟶ B'''}
        (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
        (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'') (comm' : d' ≫ ψ₁ = ψ₀ ≫ d'')
        (χ₀ : A'' ⟶ A''') (χ₁ : B'' ⟶ B''') (comm'' : d'' ≫ χ₁ = χ₀ ≫ d'''),
        c (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
            (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc])
            χ₀ χ₁ comm'' ≪≫ Functor.isoWhiskerRight (c φ₀ φ₁ comm ψ₀ ψ₁ comm') _ ≪≫
            Functor.associator _ _ _ =
          eqToIso (by simp only [Category.assoc]) ≪≫
            c φ₀ φ₁ comm (ψ₀ ≫ χ₀) (ψ₁ ≫ χ₁)
              (by rw [← Category.assoc, comm', Category.assoc, comm'', Category.assoc]) ≪≫
            Functor.isoWhiskerLeft _ (c ψ₀ ψ₁ comm' χ₀ χ₁ comm'')) ∧
      (∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
        (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d'),
        c (𝟙 A) (𝟙 B) (by simp) φ₀ φ₁ comm ≪≫ Functor.isoWhiskerRight (ι d) _ ≪≫
            Functor.leftUnitor _ = eqToIso (by simp only [Category.id_comp]) ∧
          c φ₀ φ₁ comm (𝟙 A') (𝟙 B') (by simp) ≪≫ Functor.isoWhiskerLeft _ (ι d') ≪≫
            Functor.rightUnitor _ = eqToIso (by simp only [Category.comp_id])) ∧
      (∀ {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}}
        {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
        (φ₀ φ'₀ : A ⟶ A') (φ₁ φ'₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
        (comm₂ : d ≫ φ'₁ = φ'₀ ≫ d') (k : B ⟶ A') (hk₀ : d ≫ k = φ'₀ - φ₀)
        (hk₁ : k ≫ d' = φ'₁ - φ₁) (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'')
        (comm' : d' ≫ ψ₁ = ψ₀ ≫ d''),
        QuotientObject.homotopyIso _ _ (k ≫ ψ₀)
            (by rw [← Category.assoc, hk₀, Preadditive.sub_comp])
            (by rw [Category.assoc, ← comm', ← Category.assoc, hk₁, Preadditive.sub_comp]) ≪≫
            c φ'₀ φ'₁ comm₂ ψ₀ ψ₁ comm' =
          c φ₀ φ₁ comm ψ₀ ψ₁ comm' ≪≫
            Functor.isoWhiskerRight (QuotientObject.homotopyIso comm comm₂ k hk₀ hk₁) _) ∧
      (∀ {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}}
        {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
        (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
        (ψ₀ ψ'₀ : A' ⟶ A'') (ψ₁ ψ'₁ : B' ⟶ B'') (comm' : d' ≫ ψ₁ = ψ₀ ≫ d'')
        (comm₂ : d' ≫ ψ'₁ = ψ'₀ ≫ d'') (k : B' ⟶ A'') (hk₀ : d' ≫ k = ψ'₀ - ψ₀)
        (hk₁ : k ≫ d'' = ψ'₁ - ψ₁),
        QuotientObject.homotopyIso _ _ (φ₁ ≫ k)
            (by rw [← Category.assoc, comm, Category.assoc, hk₀, Preadditive.comp_sub])
            (by rw [Category.assoc, hk₁, Preadditive.comp_sub]) ≪≫
            c φ₀ φ₁ comm ψ'₀ ψ'₁ comm₂ =
          c φ₀ φ₁ comm ψ₀ ψ₁ comm' ≪≫
            Functor.isoWhiskerLeft _ (QuotientObject.homotopyIso comm' comm₂ k hk₀ hk₁)) ∧
      (∀ {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (x : QuotientObject J A B d) (X : C)
        (p : x.torsor.sheaf.obj.obj (op X)),
        ((ι d).inv.app x).toIso.hom.hom.hom.app (op X) p =
          (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A))).hom.app (op X) p) ∧
      (∀ {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}}
        {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
        (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
        (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'') (comm' : d' ≫ ψ₁ = ψ₀ ≫ d'')
        (x : QuotientObject J A B d) (X : C) (p : x.torsor.sheaf.obj.obj (op X))
        (ν' : A'.obj.obj (op X)) (ν'' : A''.obj.obj (op X)),
        ((c φ₀ φ₁ comm ψ₀ ψ₁ comm').inv.app x).toIso.hom.hom.hom.app (op X)
            (abelianSheafToGrpSheafObjEquiv A'' (op X) (Multiplicative.ofAdd ν'') •
              ((x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).toMap
                  ((abelianSheafToGrpSheaf J).map ψ₀)).hom.app (op X)
                (abelianSheafToGrpSheafObjEquiv A' (op X) (Multiplicative.ofAdd ν') •
                  (x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app (op X) p)) =
          abelianSheafToGrpSheafObjEquiv A'' (op X)
              (Multiplicative.ofAdd (ψ₀.hom.app (op X) ν' + ν'')) •
            (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀))).hom.app (op X) p) := by
  obtain ⟨ι, hι⟩ := QuotientObject.exists_canonical_pushforward_unit (J := J)
  obtain ⟨c, hc⟩ := QuotientObject.exists_canonical_pushforward_compositor (J := J)
  exact ⟨ι, c, QuotientObject.canonical_pushforward_associativity c hc,
    QuotientObject.canonical_pushforward_units ι c hι hc,
    QuotientObject.canonical_pushforward_whisker_right c hc,
    QuotientObject.canonical_pushforward_whisker_left c hc, hι, hc⟩

end HodgeAtoms.Stack
