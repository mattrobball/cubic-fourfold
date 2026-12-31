module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

/-!
# The function field of an integral closed substack

New-layer restatement (stacks over a base scheme `S`, any universe `u`; algebraic spaces are
TauCeti's `AlgSpace`) of the old file `…/cycle_pushforward/substack_function_field.lean` (stated
there over `Spec ℂ` at universe 0). Nothing here uses the complex numbers. The coarse space is
chosen from `coarseModuliSpace_exists` over a separated Noetherian base. The old `ℂ`-algebra
isomorphism of function fields becomes a ring isomorphism, determined by its compatibility with the
two open immersions.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory








section CoarsePairGerm

variable {B : Scheme.{u}} (X : StackOver B) (W : IntegralClosedSubstack X)


end CoarsePairGerm

/-- For a stack `F` over `B` that is Deligne--Mumford, separated and of finite type over `B`, with
two coarse moduli spaces `(M₁, π₁)` and `(M₂, π₂)`: morphisms `f : M₁ ⟶ M₂` and `g : M₂ ⟶ M₁` of
algebraic spaces with `f ∘ π₁ ≅ π₂` and `g ∘ π₂ ≅ π₁` (invertible modifications) are mutually
inverse. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_factorizations_inverse"]
theorem coarseFactorizations_inverse {B : Scheme.{u}} (F : StackOver B)
    (hDM : IsDeligneMumford F.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack F)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack F)
    (M₁ M₂ : AlgSpace.{u})
    (π₁ : StackInGroupoids.Hom F.X (ofAlgSpace M₁))
    (π₂ : StackInGroupoids.Hom F.X (ofAlgSpace M₂))
    (hCoarse₁ : coarseModuliSpaceDMStack F hDM hSep hFT M₁ π₁)
    (hCoarse₂ : coarseModuliSpaceDMStack F hDM hSep hFT M₂ π₂)
    (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₁)
    (hf : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π₁.vcomp (HodgeAtoms.Stack.ofPresheafHom f.hom)) π₂))
    (hg : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π₂.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)) π₁)) :
    f ≫ g = 𝟙 M₁ ∧ g ≫ f = 𝟙 M₂ := by
  classical
  rcases hf with ⟨hfMod⟩
  rcases hg with ⟨hgMod⟩
  have discSub : ∀ (A : SchemePresheaf.{u}) (S : Scheme.{u})
      (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} A).obj ⟨op S⟩) (f g : x ⟶ y), f = g := by
    intro A S x y f g
    cases f
    cases g
    rfl
  have mkMod : ∀ {A : AlgSpace.{u}}
      {α β : StackInGroupoids.Hom F.X (ofAlgSpace A)},
      (∀ (S : Scheme.{u}) (y : F.X.toSchPseudofunctor.obj ⟨op S⟩),
        pt A.obj ((α.app ⟨op S⟩).toFunctor.obj y) =
          pt A.obj ((β.app ⟨op S⟩).toFunctor.obj y)) →
      Nonempty (Pseudofunctor.StrongTrans.Modification α β) := by
    intro A α β hpt
    refine ⟨{
      app := fun d => Cat.Hom₂.ofNatTrans
        { app := fun x => homOfEq A.obj (hpt d.as.unop x)
          naturality := fun _ _ _ => discSub A.obj d.as.unop _ _ _ _ }
      naturality := fun {a b} f => by
        ext x
        exact discSub A.obj b.as.unop _ _ _ _ }⟩
  have hfPt : ∀ (S : Scheme.{u}) (y : F.X.toSchPseudofunctor.obj ⟨op S⟩),
      f.hom.app (op S) (pt M₁.obj ((π₁.app ⟨op S⟩).toFunctor.obj y)) =
        pt M₂.obj ((π₂.app ⟨op S⟩).toFunctor.obj y) :=
    fun S y => hom_eq M₂.obj ((hfMod.app ⟨op S⟩).toNatTrans.app y)
  have hgPt : ∀ (S : Scheme.{u}) (y : F.X.toSchPseudofunctor.obj ⟨op S⟩),
      g.hom.app (op S) (pt M₂.obj ((π₂.app ⟨op S⟩).toFunctor.obj y)) =
        pt M₁.obj ((π₁.app ⟨op S⟩).toFunctor.obj y) :=
    fun S y => hom_eq M₁.obj ((hgMod.app ⟨op S⟩).toNatTrans.app y)
  have hfg : f ≫ g = (hCoarse₁.1 M₁ π₁).choose := by
    have huniq := (hCoarse₁.1 M₁ π₁).choose_spec.2
    exact huniq (f ≫ g) (mkMod fun S y => by
      change g.hom.app (op S) (f.hom.app (op S)
        (pt M₁.obj ((π₁.app ⟨op S⟩).toFunctor.obj y))) = _
      rw [hfPt, hgPt])
  have h₁ : 𝟙 M₁ = (hCoarse₁.1 M₁ π₁).choose :=
    (hCoarse₁.1 M₁ π₁).choose_spec.2 (𝟙 M₁) (mkMod fun _ _ => rfl)
  have hgf : g ≫ f = (hCoarse₂.1 M₂ π₂).choose := by
    have huniq := (hCoarse₂.1 M₂ π₂).choose_spec.2
    exact huniq (g ≫ f) (mkMod fun S y => by
      change f.hom.app (op S) (g.hom.app (op S)
        (pt M₂.obj ((π₂.app ⟨op S⟩).toFunctor.obj y))) = _
      rw [hgPt, hfPt])
  have h₂ : 𝟙 M₂ = (hCoarse₂.1 M₂ π₂).choose :=
    (hCoarse₂.1 M₂ π₂).choose_spec.2 (𝟙 M₂) (mkMod fun _ _ => rfl)
  exact ⟨hfg.trans h₁.symm, hgf.trans h₂.symm⟩



/- The pointwise range statement is separated as a child: it is the stack-to-coarse-space
   compatibility needed before applying the open immersion argument below. -/


end HodgeAtoms.Stack
