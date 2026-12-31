module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_ess_surj_project_base
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_ess_surj_fixed_base
public import Mathlib.CategoryTheory.Sites.Descent.IsStack

@[expose] public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe vc uc v u

/-- Effectiveness of descent for the total pseudofunctor. -/
@[blueprint "total_stack_ess_surj"]
theorem totalStack_essSurj {C : Type uc} [Category.{vc} C] (K : GrothendieckTopology C)
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    (hX : X.IsStack K)
    (hP : P.IsStack ((Pseudofunctor.CoGrothendieck.forget X).inducedTopology K)) :
    ∀ {S : C} (R : Sieve S), R ∈ K S →
      ((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).EssSurj := by
  intro S R hR
  constructor
  intro D
  obtain ⟨x, ⟨e⟩⟩ := totalStackEssSurj_projectBase K X P hX R hR D
  exact totalStackEssSurj_fixedBase K X P hP R hR D x e

end HodgeAtoms.Stack
