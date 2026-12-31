module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_quotient_linear_picard.data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_quotient_linear_picard.data
import all HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.linear_picard_transport.pullback_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data.api

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {M N : SheafOfModules.{w} (ringCatSheaf O)} (d : M ⟶ N)

/-- The scalar functors of the linear Picard structure of a module quotient are the functors
given by multiplication by scalars. -/
@[blueprint "module_quotient_linear_picard_scalar_iso"]
theorem quotientPicardLinear_scalar_iso (U : C) (s : O.obj.obj (op U)) :
    Nonempty ((quotientPicardLinear O d).scalar U s ≅ moduleScalar d U s) :=
  ⟨Iso.refl (moduleScalar d U s)⟩

end HodgeAtoms.Stack
