module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.monoidal_stack_morphism

/-!
# Monoidality of a composition modification

For monoidal stack-morphism data `F`, `G`, `H` between the quotient stacks of three two-term
complexes of abelian sheaves (`Stack.QuotientObject.MonoidalStackMorphism`), chain maps
`φ = (φ₀, φ₁)` and `ψ = (ψ₀, ψ₁)`, and a modification `Γ` from `H`'s transformation of `ψ ∘ φ` to the
vertical composite of `F`'s transformation of `φ` and `G`'s transformation of `ψ`, the predicate
says that every component of `Γ` is invertible and monoidal.

This restates, on the quotient stacks built on TauCeti's torsors, the project's old
`composition_monoidality` (same predicate).
-/

@[expose] public noncomputable section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
variable {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}}
variable {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}

/-- A composition modification is fibrewise invertible and monoidal for the selected
monoidal structures on the two chain-map pushforwards and their composite. -/
@[blueprint "def.stack_layer.users.normal_cone.composition_monoidality"]
def QuotientObject.MonoidalStackMorphism.compositionMonoidal
    (M : ∀ U : C, MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩))
    (M' : ∀ U : C, MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩))
    (M'' : ∀ U : C, MonoidalCategory ((abelianQuotientStack J A'' B'' d'').obj ⟨op U⟩))
    (S : ∀ U : C, letI := M U; SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩))
    (S' : ∀ U : C, letI := M' U; SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩))
    (S'' : ∀ U : C, letI := M'' U;
      SymmetricCategory ((abelianQuotientStack J A'' B'' d'').obj ⟨op U⟩))
    (F : QuotientObject.MonoidalStackMorphism J A B A' B' d d' M M' S S')
    (G : QuotientObject.MonoidalStackMorphism J A' B' A'' B'' d' d'' M' M'' S' S'')
    (H : QuotientObject.MonoidalStackMorphism J A B A'' B'' d d'' M M'' S S'')
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d')
    (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'') (k : d' ≫ ψ₁ = ψ₀ ≫ d'')
    (Γ : Pseudofunctor.StrongTrans.Modification
      (H.trans (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) (by rw [← Category.assoc, h, Category.assoc, k, Category.assoc]))
      (Pseudofunctor.StrongTrans.vcomp (F.trans φ₀ φ₁ h) (G.trans ψ₀ ψ₁ k))) : Prop :=
  ∀ U : C,
    letI := M U; letI := M' U; letI := M'' U
    letI := S U; letI := S' U; letI := S'' U
    letI : ((F.trans φ₀ φ₁ h).app ⟨op U⟩).toFunctor.Braided := F.fiber φ₀ φ₁ h U
    letI : ((G.trans ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor.Braided := G.fiber ψ₀ ψ₁ k U
    letI : ((H.trans (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
      (by rw [← Category.assoc, h, Category.assoc, k, Category.assoc])).app ⟨op U⟩).toFunctor.Braided :=
      H.fiber _ _ _ U
    letI : ((Pseudofunctor.StrongTrans.vcomp (F.trans φ₀ φ₁ h)
        (G.trans ψ₀ ψ₁ k)).app ⟨op U⟩).toFunctor.Monoidal :=
      inferInstanceAs (((F.trans φ₀ φ₁ h).app ⟨op U⟩).toFunctor ⋙
        ((G.trans ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor).Monoidal
    IsIso (Γ.app ⟨op U⟩) ∧ NatTrans.IsMonoidal (Γ.app ⟨op U⟩).toNatTrans

end HodgeAtoms.Stack
