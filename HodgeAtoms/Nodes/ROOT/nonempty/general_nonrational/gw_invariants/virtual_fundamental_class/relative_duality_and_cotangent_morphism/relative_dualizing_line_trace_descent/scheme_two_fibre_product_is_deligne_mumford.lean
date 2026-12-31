module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

@[expose] public section

open CategoryTheory AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The stack 2-fibre product of two morphisms of representable scheme stacks
is Deligne-Mumford. -/
@[blueprint "scheme_two_fibre_product_is_deligne_mumford"]
theorem schemeTwoFibreProduct_isDeligneMumford {C S S' : Scheme.{u}}
    (f : C ⟶ S) (g : S' ⟶ S) :
    IsDeligneMumford (twoFibreProductStack (schemeStackMap f) (schemeStackMap g)) := by
  apply dmStackFibreProduct_isDeligneMumford
  · exact schemeStack_isDeligneMumford C
  · exact schemeStack_isDeligneMumford S
  · exact schemeStack_isDeligneMumford S'

end HodgeAtoms.SchemeEtaleZariski
