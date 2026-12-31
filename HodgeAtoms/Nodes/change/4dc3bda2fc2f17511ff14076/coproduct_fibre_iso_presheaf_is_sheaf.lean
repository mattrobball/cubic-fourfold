module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.iso_class_presheaf_two_fibre_product_isSheaf_of_thin

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

/-- The iso-class presheaf of the fibres of a 2-fibre product of scheme stacks over a stack
in groupoids is an fppf sheaf: descent for the 2-fibre product pseudofunctor gives gluing of
objects, and morphisms are unique, so isomorphism classes glue and are separated. -/
@[blueprint "coproduct_fibre_iso_presheaf_is_sheaf"]
theorem coproductFibreIsoPresheaf_isSheaf {S T : Scheme.{u}} {X : StackInGroupoids.{u}}
    (a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor) :
    Presheaf.IsSheaf Scheme.fppfTopology (coproductFibreIsoPresheaf a t) := by
  refine (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).mpr ?_
  exact iso_class_presheaf_two_fibre_product_isSheaf_of_thin a t
    (fun b c d => coproductFibrePullback_subsingleton_hom c d)

end HodgeAtoms.Stack
