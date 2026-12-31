module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The functor at `b` of the scheme-stack map induced by `φ` sends the point of `b`
corresponding to `ψ : b ⟶ S` to the point corresponding to `ψ ≫ φ : b ⟶ S'`. -/
@[blueprint "scheme_stack_map_app_obj_point"]
theorem schemeStackMap_app_obj_point {S S' : Scheme.{u}} (φ : S ⟶ S')
    {b : Scheme.{u}ᵒᵖ} (ψ : b.unop ⟶ S) :
    ((schemeStackMap φ).app ⟨b⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b).symm ψ) =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S') b).symm (ψ ≫ φ) := by
  rw [HodgeAtoms.schemeStackMap_def]
  refine (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S') b).injective ?_
  rw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj,
    Equiv.apply_symm_apply]
  rfl

end HodgeAtoms.Stack
