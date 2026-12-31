module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow
public import Mathlib.CategoryTheory.Abelian.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack

/-!
# The Picard stack of a complex of abelian sheaves

For a cochain complex `K` of sheaves of abelian groups on a site, the Picard stack of `K` in
degrees `[0, 1]` is the quotient stack `[ker d¹ / coker d⁻¹]` (`Stack.abelianQuotientStack`) with
the morphism induced by `d⁰`.

This restates, on the quotient stack built on TauCeti's torsors, the project's old
`picard_stack_of_complex`.
-/

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- For an arbitrary cochain complex of abelian sheaves, its Picard stack in degrees `[0,1]` is
the quotient stack of the kernel of `d¹` by the cokernel of `d⁻¹`, with the differential induced
by `d⁰`. -/
@[blueprint "def.stack_layer.users.normal_cone.picard_stack_of_complex"]
noncomputable def picardStackOfComplex {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C)
    [Abelian (Sheaf J AddCommGrpCat.{w})]
    (K : HomologicalComplex (Sheaf J AddCommGrpCat.{w}) (ComplexShape.up ℤ)) :
    Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat :=
  let arrow := (goodTruncationArrow _).obj K
  abelianQuotientStack J arrow.left arrow.right arrow.hom

end HodgeAtoms.Stack
