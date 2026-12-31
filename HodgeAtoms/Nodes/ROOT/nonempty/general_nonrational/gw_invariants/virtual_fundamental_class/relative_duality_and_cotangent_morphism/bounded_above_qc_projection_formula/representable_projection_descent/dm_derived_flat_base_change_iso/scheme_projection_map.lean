module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Given a morphism `f : X -> schemeStack S0` and a morphism `e : schemeStack T -> X`
from a scheme stack, `e` followed by `f` is the scheme-stack map of a morphism of schemes
`T -> S0`. -/
theorem exists_schemeStackMap_eq_vcomp
    {X : StackInGroupoids.{u}} {T S0 : Scheme.{u}}
    (f : StackInGroupoids.Hom X (schemeStack S0))
    (e : StackInGroupoids.Hom (schemeStack T) X) :
    ∃ f0 : T ⟶ S0, schemeStackMap f0 = Pseudofunctor.StrongTrans.vcomp e f := by
  refine ⟨yoneda.preimage (homOfStrongTrans
    (X := yoneda.obj T) (Y := yoneda.obj S0)
    (Pseudofunctor.StrongTrans.vcomp e f)), ?_⟩
  exact schemeStackMap_preimage_homOfStrongTrans _

end HodgeAtoms.Stack
