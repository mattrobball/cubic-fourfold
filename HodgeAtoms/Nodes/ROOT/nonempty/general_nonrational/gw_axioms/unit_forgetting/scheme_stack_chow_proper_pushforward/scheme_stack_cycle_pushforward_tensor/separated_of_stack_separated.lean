module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If the stack `h_U` of a scheme `U` over `B`, with structure morphism induced by `U ⟶ B`, is
separated over `B`, then the morphism `U ⟶ B` is separated. -/
@[blueprint "scheme_separated_of_stack_separated"]
theorem schemeStack_isSeparated_of_isSeparatedStack {B : Scheme.{u}} (U : Over B)
    (h : dmFiniteTypeProperStacks.IsSeparatedStack
      (⟨schemeStack U.left, schemeStackMap U.hom⟩ : StackOver B)) :
    IsSeparated U.hom := by
  let X : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj B) :=
    Over.mk (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map U.hom)
  have hX : dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace X) := by
    change dmFiniteTypeProperStacks.IsSeparatedStack
      (⟨schemeStack U.left, schemeStackMap U.hom⟩ : StackOver B)
    exact h
  have hq : IsSeparatedHom X.hom.hom :=
    (algebraic_space_agreement_separated X).mp hX
  have hq' : IsSeparatedHom (yoneda.map U.hom) := by
    change IsSeparatedHom X.hom.hom
    exact hq
  exact (scheme_agreement U.hom).2.2.2.2.2.1.mp hq'

end HodgeAtoms.Stack
