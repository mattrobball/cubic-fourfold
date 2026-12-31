module

public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.categoricalPullback_small_eq_of_hom

public section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- Any morphism in the categorical pullback of two functors out of lifted discrete
categories identifies its endpoints. -/
theorem categoricalPullbackULift_eq_of_hom {A C B : Type*} [Category B]
    {F : ULift.{w} (Discrete A) ⥤ B} {G : ULift.{w'} (Discrete C) ⥤ B}
    {c d : CategoricalPullback F G} (k : c ⟶ d) : c = d := by
  let toSmall : CategoricalPullback F G →
      CategoricalPullback (CategoryTheory.ULift.upFunctor ⋙ F)
        (CategoryTheory.ULift.upFunctor ⋙ G) :=
    fun x => ⟨x.fst.down, x.snd.down, x.iso⟩
  have h : toSmall c = toSmall d :=
    categoricalPullback_small_eq_of_hom ⟨k.fst, k.snd, k.w⟩
  exact congrArg
    (fun x => (⟨ULift.up x.fst, ULift.up x.snd, x.iso⟩ : CategoricalPullback F G)) h

end HodgeAtoms.Stack
