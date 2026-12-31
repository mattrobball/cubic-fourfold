module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe vc uc v u

/-- Projecting a total descent datum gives descent data in the base stack. -/
@[blueprint "total_stack_ess_surj_project_base"]
theorem totalStackEssSurj_projectBase {C : Type uc} [Category.{vc} C]
    (K : GrothendieckTopology C)
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    (hX : X.IsStack K) {S : C} (R : Sieve S) (hR : R ∈ K S)
    (D : (totalStack P).DescentData (fun (f : R.arrows.category) ↦ f.obj.hom)) :
    ∃ x : X.obj ⟨op S⟩,
      Nonempty ((X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x ≅
        (Pseudofunctor.StrongTrans.mapDescentData (totalStackProj P) (fun (f : R.arrows.category) ↦ f.obj.hom)).obj D) := by
  exact (hX.essSurj_of_sieve R hR).mem_essImage _

end HodgeAtoms.Stack
