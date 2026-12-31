module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_trans
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_symm_stack
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack

universe u v w

attribute [local instance] CategoryTheory.uliftCategory

/-- Transfer of a coarse moduli space along an equivalence, across two bases: if `F₁` over
`B₁` and `F₂` over `B₂` are related by quasi-inverse morphisms `e, e'` of stacks in groupoids
and `(M, π)` is a coarse moduli space of `F₂`, then `(M, e ≫ π)` is a coarse moduli space
of `F₁`. The coarse property depends only on the underlying stacks in groupoids, so the two
bases may differ. -/
@[blueprint "stack_div_anchor_model_retarget_generic_evaluation_field_package_coarse_of_equiv"]
theorem coarseModuliSpaceOfEquivTwoBases {B₁ B₂ : Scheme.{u}}
    (F₁ : StackOver B₁) (F₂ : StackOver B₂)
    (hDM₁ : IsDeligneMumford F₁.X) (hSep₁ : dmFiniteTypeProperStacks.IsSeparatedStack F₁)
    (hFT₁ : dmFiniteTypeProperStacks.IsFiniteTypeStack F₁)
    (hDM₂ : IsDeligneMumford F₂.X) (hSep₂ : dmFiniteTypeProperStacks.IsSeparatedStack F₂)
    (hFT₂ : dmFiniteTypeProperStacks.IsFiniteTypeStack F₂)
    (e : StackInGroupoids.Hom F₁.X F₂.X) (e' : StackInGroupoids.Hom F₂.X F₁.X)
    (hee' : Nonempty (Pseudofunctor.StrongTrans.Modification
      (e.vcomp e') (Pseudofunctor.StrongTrans.id _)))
    (he'e : Nonempty (Pseudofunctor.StrongTrans.Modification
      (e'.vcomp e) (Pseudofunctor.StrongTrans.id _)))
    (M : AlgSpace.{u}) (π : StackInGroupoids.Hom F₂.X (ofAlgSpace M))
    (hC : coarseModuliSpaceDMStack F₂ hDM₂ hSep₂ hFT₂ M π) :
    coarseModuliSpaceDMStack F₁ hDM₁ hSep₁ hFT₁ M (e.vcomp π) := by
  constructor
  · intro A g
    obtain ⟨f, hf, huniq⟩ := hC.1 A (e'.vcomp g)
    refine ⟨f, ?_, fun f' hf' => ?_⟩
    · have h1 := (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft e ⟨Γ⟩).as) hf)
      have h2 := (hee'.map fun Γ => (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ g).as)
      exact nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator e π _).hom.as⟩)
        (nonempty_modification_trans h1 (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator e e' g).inv.as⟩) (nonempty_modification_trans h2 (⟨(Pseudofunctor.StrongTrans.leftUnitor g).hom.as⟩))))
    · apply huniq f'
      have h1 := (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft e' ⟨Γ⟩).as) hf')
      have h2 := ((nonempty_modification_symm_stack he'e).map fun Γ => (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ (π.vcomp (HodgeAtoms.Stack.ofPresheafHom f'.hom))).as)
      exact nonempty_modification_trans (nonempty_modification_symm_stack (G := ofAlgSpace A)
          (⟨(Pseudofunctor.StrongTrans.leftUnitor (π.vcomp (HodgeAtoms.Stack.ofPresheafHom f'.hom))).hom.as⟩))
        (nonempty_modification_trans h2 (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator e' e _).hom.as⟩)
          (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.whiskerLeft e' ((Pseudofunctor.StrongTrans.associator e π _).inv)).as⟩) h1)))
  · refine IsGeometricPointBijection.of_obj (fun L _ _ m => ?_) (fun L _ _ x₁ x₂ hEq => ?_)
    · obtain ⟨y, hy⟩ := hC.2.exists_obj L m
      let x : F₁.X.toSchPseudofunctor.obj ⟨op (Spec (.of L))⟩ :=
        (e'.app ⟨op (Spec (.of L))⟩).toFunctor.obj y
      obtain ⟨Γ⟩ := he'e
      have _ : IsGroupoid (F₂.X.toSchPseudofunctor.obj ⟨op (Spec (.of L))⟩) :=
        F₂.X.isGroupoid (Spec (.of L))
      let hIso : (e.app ⟨op (Spec (.of L))⟩).toFunctor.obj x ≅ y :=
        @asIso _ _ _ _ ((Γ.app ⟨op (Spec (.of L))⟩).toNatTrans.app y) (IsGroupoid.all_isIso _)
      refine ⟨x, ?_⟩
      exact (hom_eq M.obj ((π.app ⟨op (Spec (.of L))⟩).toFunctor.map hIso.hom)).trans hy
    · obtain ⟨i⟩ := hC.2.nonempty_iso_obj L hEq
      obtain ⟨Γ⟩ := hee'
      have _ : IsGroupoid (F₁.X.toSchPseudofunctor.obj ⟨op (Spec (.of L))⟩) :=
        F₁.X.isGroupoid (Spec (.of L))
      let a₁ : (e'.app ⟨op (Spec (.of L))⟩).toFunctor.obj
          ((e.app ⟨op (Spec (.of L))⟩).toFunctor.obj x₁) ≅ x₁ :=
        @asIso _ _ _ _ ((Γ.app ⟨op (Spec (.of L))⟩).toNatTrans.app x₁) (IsGroupoid.all_isIso _)
      let a₂ : (e'.app ⟨op (Spec (.of L))⟩).toFunctor.obj
          ((e.app ⟨op (Spec (.of L))⟩).toFunctor.obj x₂) ≅ x₂ :=
        @asIso _ _ _ _ ((Γ.app ⟨op (Spec (.of L))⟩).toNatTrans.app x₂) (IsGroupoid.all_isIso _)
      exact ⟨a₁.symm ≪≫ (e'.app ⟨op (Spec (.of L))⟩).toFunctor.mapIso i ≪≫ a₂⟩

end HodgeAtoms.Stack
