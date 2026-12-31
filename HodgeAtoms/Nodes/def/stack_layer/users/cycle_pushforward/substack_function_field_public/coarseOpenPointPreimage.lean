module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_open_point_map
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

/-!
# The function field of an integral closed substack

New-layer restatement (stacks over a base scheme `S`, any universe `u`; algebraic spaces are
TauCeti's `AlgSpace`) of the old file `…/cycle_pushforward/substack_function_field.lean` (stated
there over `Spec ℂ` at universe 0). Nothing here uses the complex numbers. The coarse space is
chosen from `coarseModuliSpace_exists` over a separated Noetherian base. The old `ℂ`-algebra
isomorphism of function fields becomes a ring isomorphism, determined by its compatibility with the
two open immersions.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory






/-- The coarse open point preimage for a stack in groupoids `F` and a strong transformation `π`
from its underlying pseudofunctor to the discrete pseudofunctor associated to a scheme presheaf
`M`: the preimage under the map on points induced by `π` (`coarseOpenPointMap`) of the image of
the map on points `|V| -> |M|` induced by `j`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_open_point_preimage"]
def coarseOpenPointPreimage {F : StackInGroupoids.{u}} {M : SchemePresheaf.{u}}
    (π : F.toSchPseudofunctor.StrongTrans (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} M)) {V : Scheme.{u}}
    (j : yoneda.obj V ⟶ M) : Set (dmFiniteTypeProperStacks.points F) := by
  change Set (StackPoints F)
  exact (coarseOpenPointMap π) ⁻¹' Set.range (Points.map j)


section CoarsePairGerm



end CoarsePairGerm




/- The pointwise range statement is separated as a child: it is the stack-to-coarse-space
   compatibility needed before applying the open immersion argument below. -/


end HodgeAtoms.Stack
