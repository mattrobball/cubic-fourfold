module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.actFst
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import StacksFrontier.CategoryTheory.Limits.FilteredColimitCatTwoFibreProduct

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack
open CategoryTheory.Limits.CategoricalPullback

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}} {G : Over S}

/-- Objects of a categorical pullback over a category with subsingleton hom-sets are
determined by their two components. -/
private lemma cp_obj_ext {A B C : Type*} [Category A] [Category B] [Category C]
    {F : A ⥤ B} {G : C ⥤ B} (hs : ∀ a b : B, Subsingleton (a ⟶ b))
    {x y : CategoryTheory.Limits.CategoricalPullback F G}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  exact Stacks.CategoryTheory.Cat.categoricalPullback_obj_ext h1 h2 ((hs _ _).elim _ _)

/-- Morphisms of a categorical pullback with equal endpoints are equal when their
components are. -/
private lemma cp_hom_heq {A B C : Type*} [Category A] [Category B] [Category C]
    {F : A ⥤ B} {G : C ⥤ B} {x x' y y' : CategoryTheory.Limits.CategoricalPullback F G}
    (hx : x = x') (hy : y = y') (f : x ⟶ y) (g : x' ⟶ y')
    (h1 : HEq f.fst g.fst) (h2 : HEq f.snd g.snd) : HEq f g := by
  subst hx hy
  exact heq_of_eq (CategoryTheory.Limits.CategoricalPullback.hom_ext (eq_of_heq h1) (eq_of_heq h2))

/-- Two morphisms into the action product of `G` and `X` over `S` agree when their
group components and their `X` components agree. -/
@[blueprint "HodgeAtoms.equivariantLinearization_hbq_action_product_hom_ext"]
theorem equivariantLinearization_hbq_action_product_hom_ext {X Y : StackInGroupoids.{u}}
    {toBase : StackInGroupoids.Hom X (schemeStack S)}
    {α β : StackInGroupoids.Hom Y (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X}
    (h₁ : Pseudofunctor.StrongTrans.vcomp α (actFst (G := G) toBase) =
      Pseudofunctor.StrongTrans.vcomp β (actFst (G := G) toBase))
    (h₂ : Pseudofunctor.StrongTrans.vcomp α
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) =
      Pseudofunctor.StrongTrans.vcomp β
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)) :
    α = β := by
  have hs (V : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      ∀ a b : (schemeStack S).toSchPseudofunctor.obj V, Subsingleton (a ⟶ b) := by
    rw [schemeStack_toSchPseudofunctor]
    intro a b
    infer_instance
  have hobj : ∀ V y, (α.app V).toFunctor.obj y = (β.app V).toFunctor.obj y := fun V y =>
    cp_obj_ext (hs V)
      (Functor.congr_obj (congrArg (fun t => (t.app V).toFunctor) h₁) y)
      (Functor.congr_obj (congrArg (fun t => (t.app V).toFunctor) h₂) y)
  refine cat_strongTrans_ext (fun V => ?_) (fun {V W} v x => ?_)
  · apply Cat.Hom.ext
    exact Functor.hext (hobj V) (fun y y' f => cp_hom_heq (hobj V y) (hobj V y') _ _
      (Functor.hcongr_hom (congrArg (fun t => (t.app V).toFunctor) h₁) f)
      (Functor.hcongr_hom (congrArg (fun t => (t.app V).toFunctor) h₂) f))
  · have k₁ : ∀ γ : StackInGroupoids.Hom Y (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X,
        ((Pseudofunctor.StrongTrans.vcomp γ (actFst (G := G) toBase)).naturality v).hom.toNatTrans.app x =
          ((γ.naturality v).hom.toNatTrans.app x).fst := fun γ =>
      (Pseudofunctor.StrongTrans.comp_naturality_hom_app γ _ v x).trans (Category.comp_id _)
    have k₂ : ∀ γ : StackInGroupoids.Hom Y (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X,
        ((Pseudofunctor.StrongTrans.vcomp γ (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor
          (S := S) (G := G) ⟨X, toBase⟩)).naturality v).hom.toNatTrans.app x =
          ((γ.naturality v).hom.toNatTrans.app x).snd := fun γ =>
      (Pseudofunctor.StrongTrans.comp_naturality_hom_app γ _ v x).trans (Category.comp_id _)
    refine cp_hom_heq (f := (α.naturality v).hom.toNatTrans.app x)
      (g := (β.naturality v).hom.toNatTrans.app x) ?_ ?_ ?_ ?_
    · exact hobj W _
    · exact congrArg ((groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor.map v).toFunctor.obj
        (hobj V x)
    · exact (heq_of_eq (k₁ α).symm).trans
        ((congr_arg_heq (fun t => (t.naturality v).hom.toNatTrans.app x) h₁).trans
          (heq_of_eq (k₁ β)))
    · exact (heq_of_eq (k₂ α).symm).trans
        ((congr_arg_heq (fun t => (t.naturality v).hom.toNatTrans.app x) h₂).trans
          (heq_of_eq (k₂ β)))

end HodgeAtoms
