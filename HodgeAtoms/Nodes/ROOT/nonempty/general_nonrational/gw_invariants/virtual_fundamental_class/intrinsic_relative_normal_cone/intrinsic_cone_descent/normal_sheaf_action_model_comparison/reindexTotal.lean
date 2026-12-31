module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe v u

/-- Precomposition along an equivalence of base categories induces an
equivalence of contravariant Grothendieck constructions, over the equivalence. -/
@[blueprint "normal_sheaf_action_model_comparison_reindex_total"]
theorem coGrothendieckPrecompEquivalenceOfEquivalence {C D : Type*} [Category C] [Category D]
    (e : C ≌ D) (P : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat.{v, u}) :
    ∃ re : (e.functor.op.toPseudofunctor.comp P).CoGrothendieck ≌ P.CoGrothendieck,
      re.functor = coGrothendieckPrecomp e.functor P ∧
      re.functor ⋙ Pseudofunctor.CoGrothendieck.forget P =
        Pseudofunctor.CoGrothendieck.forget _ ⋙ e.functor := by
  have := coGrothendieckPrecomp_isEquivalence e.functor P
  exact ⟨(coGrothendieckPrecomp e.functor P).asEquivalence, rfl, rfl⟩

end HodgeAtoms.Stack
