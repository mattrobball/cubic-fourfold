module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated.isom_to_base_proper
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleStack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
@[expose] public section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry

/-- The projective bundle of a finite locally free module on a separated Deligne–Mumford stack
is separated. It is algebraic because it is Deligne–Mumford. For objects over a test scheme
with the same structure map to the base, the isomorphism projection is proper. -/
@[blueprint "def.locally_free_section_zero_substack.stack_projective_bundle_is_separated"]
theorem stackProjectiveBundle_isSeparated
    {S : Scheme.{u}} {Y : Stack.StackOver S} (hY : IsDeligneMumford Y.X)
    (hYsep : Stack.dmFiniteTypeProperStacks.IsSeparatedStack Y)
    (F : SheafOfModules.{u + 1} (Stack.structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : Stack.EtaleModuleHasRank F r) :
    Stack.dmFiniteTypeProperStacks.IsSeparatedStack
      (Stack.stackProjectiveBundleStack Y hY F hF) := by
  refine ⟨(Stack.stackProjectiveBundle_isDeligneMumford hY F hF).isAlgebraicStack, ?_⟩
  intro T a b hstr R
  exact Stack.stackProjectiveBundle_isomToBase_isProper hY hYsep F hF T a b hstr R

end HodgeAtoms
