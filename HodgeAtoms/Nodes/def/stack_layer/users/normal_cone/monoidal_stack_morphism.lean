module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack

/-!
# Monoidal stack-morphism data between quotient stacks

Data making the morphisms of quotient stacks `[B/A] ⟶ [B'/A']` (`Stack.abelianQuotientStack`)
induced by chain maps monoidal, additive in the chain map and unital at the zero map.

This restates, on the quotient stack built on TauCeti's torsors, the project's old
`monoidal_stack_morphism`, with the fibre functors and restriction isomorphisms fixed.
-/

@[expose] public noncomputable section

universe w v u
open CategoryTheory Opposite

namespace HodgeAtoms.Stack
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
variable (A B A' B' : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) (d' : A' ⟶ B')

open MonoidalCategory in
/-- For two complexes and specified symmetric monoidal fibre structures, joint data
assigns to each chain map the strong transformation whose fibre functors are the slice
push-forwards and whose naturality isomorphisms are the canonical restriction comparisons.
It equips the fibre functors with braided monoidal structures and selects monoidal
restriction structures in source and target for which those comparisons are monoidal.
For each pair of maps it specifies a pointwise tensor target, its canonical monoidal
structure and an invertible monoidal sum modification; it also specifies a modification
from the zero map to the constant-unit stack transformation with invertible monoidal components. -/
@[blueprint "def.stack_layer.users.normal_cone.monoidal_stack_morphism"]
structure QuotientObject.MonoidalStackMorphism
    (M : ∀ U : C, MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩))
    (M' : ∀ U : C, MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩))
    (S : ∀ U : C, letI := M U; SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩))
    (S' : ∀ U : C, letI := M' U; SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)) where
  trans : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B'), d ≫ φ₁ = φ₀ ≫ d' →
    Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d')
  trans_app : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
    (trans φ₀ φ₁ h).app ⟨op U⟩ =
      (QuotientObject.pushforward (J := J.over U) ((J.overPullback AddCommGrpCat U).map φ₀)
        ((J.overPullback AddCommGrpCat U).map φ₁)
        (by rw [← Functor.map_comp, ← Functor.map_comp, h])).toCatHom
  trans_naturality : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d')
    {U V : C} (g : V ⟶ U),
    (trans φ₀ φ₁ h).naturality g.op.toLoc =
      eqToIso (congrArg (fun F => (abelianQuotientStack J A B d).map g.op.toLoc ≫ F)
        (trans_app φ₀ φ₁ h V)) ≪≫
      Cat.Hom.isoMk (QuotientObject.restrictionPullbackComparison φ₀ φ₁ h g) ≪≫
      eqToIso (congrArg (fun F => F ≫ (abelianQuotientStack J A' B' d').map g.op.toLoc)
        (trans_app φ₀ φ₁ h U).symm)
  fiber : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
    letI := M U; letI := M' U; letI := S U; letI := S' U; ((trans φ₀ φ₁ h).app ⟨op U⟩).toFunctor.Braided
  sourceRestriction : ∀ {U V : C} (g : V ⟶ U), letI := M U; letI := M V;
    ((abelianQuotientStack J A B d).map g.op.toLoc).toFunctor.Monoidal
  targetRestriction : ∀ {U V : C} (g : V ⟶ U), letI := M' U; letI := M' V;
    ((abelianQuotientStack J A' B' d').map g.op.toLoc).toFunctor.Monoidal
  restriction : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d')
    {U V : C} (g : V ⟶ U),
    letI := M U; letI := M V; letI := M' U; letI := M' V
    letI := S U; letI := S V; letI := S' U; letI := S' V
    letI := fiber φ₀ φ₁ h U; letI := fiber φ₀ φ₁ h V
    letI := sourceRestriction g; letI := targetRestriction g
    letI : ((abelianQuotientStack J A B d).map g.op.toLoc ≫ (trans φ₀ φ₁ h).app ⟨op V⟩).toFunctor.LaxMonoidal :=
      inferInstanceAs (((abelianQuotientStack J A B d).map g.op.toLoc).toFunctor ⋙ ((trans φ₀ φ₁ h).app ⟨op V⟩).toFunctor).LaxMonoidal
    letI : ((trans φ₀ φ₁ h).app ⟨op U⟩ ≫ (abelianQuotientStack J A' B' d').map g.op.toLoc).toFunctor.LaxMonoidal :=
      inferInstanceAs (((trans φ₀ φ₁ h).app ⟨op U⟩).toFunctor ⋙ ((abelianQuotientStack J A' B' d').map g.op.toLoc).toFunctor).LaxMonoidal
    NatTrans.IsMonoidal ((trans φ₀ φ₁ h).naturality g.op.toLoc).hom.toNatTrans
  sumTarget : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
    (_h : d ≫ φ₁ = φ₀ ≫ d') (_k : d ≫ ψ₁ = ψ₀ ≫ d'),
    Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d')
  sumTarget_app : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
    (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
    letI := M' U
    (sumTarget φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ =
      ((((trans φ₀ φ₁ h).app ⟨op U⟩).toFunctor.prod' ((trans ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor) ⋙
       tensor ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)).toCatHom
  sumTargetFiber : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
    (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
    letI := M U; letI := M' U
    ((sumTarget φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toFunctor.Monoidal
  sumTargetFiber_canonical : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
    (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
    letI := M U; letI := M' U; letI := S U; letI := S' U
    letI : ((trans φ₀ φ₁ h).app ⟨op U⟩).toFunctor.Braided := fiber φ₀ φ₁ h U
    letI : ((trans ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor.Braided := fiber ψ₀ ψ₁ k U
    let canonical : ((sumTarget φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toFunctor.Monoidal := by
      rw [sumTarget_app φ₀ ψ₀ φ₁ ψ₁ h k U]
      exact inferInstanceAs ((((trans φ₀ φ₁ h).app ⟨op U⟩).toFunctor.prod'
        ((trans ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor ⋙
        tensor ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)).Monoidal)
    sumTargetFiber φ₀ ψ₀ φ₁ ψ₁ h k U = canonical
  sumComparison : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
    (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d'),
    Pseudofunctor.StrongTrans.Modification
      (trans (φ₀ + ψ₀) (φ₁ + ψ₁) (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]))
      (sumTarget φ₀ ψ₀ φ₁ ψ₁ h k)
  sumMonoidal : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
    (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
    letI := M U; letI := M' U; letI := S U; letI := S' U
    letI := fiber (φ₀ + ψ₀) (φ₁ + ψ₁) (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]) U
    letI := sumTargetFiber φ₀ ψ₀ φ₁ ψ₁ h k U
    NatTrans.IsMonoidal ((sumComparison φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toNatTrans
  sumInvertible : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
    (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
    IsIso ((sumComparison φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩)
  zeroTarget : Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d')
  zeroTarget_app : ∀ U : C, letI := M' U;
    zeroTarget.app ⟨op U⟩ = ((Functor.const ((abelianQuotientStack J A B d).obj ⟨op U⟩)).obj
      (𝟙_ ((abelianQuotientStack J A' B' d').obj ⟨op U⟩))).toCatHom
  zeroTargetFiber : ∀ U : C, letI := M U; letI := M' U;
    (zeroTarget.app ⟨op U⟩).toFunctor.Monoidal
  zeroComparison : Pseudofunctor.StrongTrans.Modification (trans 0 0 (by simp)) zeroTarget
  zeroMonoidal : ∀ U : C,
    letI := M U; letI := M' U; letI := S U; letI := S' U
    letI : ((trans 0 0 (by simp)).app ⟨op U⟩).toFunctor.Braided := fiber 0 0 (by simp) U
    letI : (zeroTarget.app ⟨op U⟩).toFunctor.Monoidal := zeroTargetFiber U
    NatTrans.IsMonoidal (zeroComparison.app ⟨op U⟩).toNatTrans
  zeroInvertible : ∀ U : C, IsIso (zeroComparison.app ⟨op U⟩)

end HodgeAtoms.Stack

end
