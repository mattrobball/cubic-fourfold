module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.closed_inclusion_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of `closedSubstack_inclusionOver_isProper`: local finite type of the closed substack
inclusion. For every scheme `T`, `t : h_T ⟶ X` and smooth scheme atlas `U ⟶ Z ×_X h_T`, the
composite `U ⟶ T` is locally of finite type: the 2-fibre product is represented by a closed
subscheme of `T`, whose immersions are locally of finite type. -/
@[blueprint "generically_finite_image.closed_substack_inclusion_lft"]
theorem closedSubstack_inclusionOver_lft {B : Scheme.{u}} {X : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (Z : ClosedSubstack X.X)
    (hZ : IsDeligneMumford (Z.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (Z.toStackOver X)) :
    ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X.X)
        (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} (Z.inclusionOver X).left t)),
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
        (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (Z.inclusionOver X).left t)))) := by
  intro T t A
  have hclosed : IsClosedImmersion (Z.inclusionOver X).left := Z.isClosedImmersion
  exact closedInclusion_smoothAtlas_lft (Z.inclusionOver X).left hclosed T t A

end HodgeAtoms.Stack
