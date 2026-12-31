module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.cover_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.cover_amalgamation
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

/-!
# The section-pair presheaf is an étale sheaf

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`sectionPairPresheaf_isSheaf` (stated there over `Spec ℂ` at universe 0; nothing in it uses the
complex numbers). The topology reduction is Mathlib's criterion for a precoverage; separation and
amalgamation on pulled-back covering sieves are the two lemmas `cover_separated` and
`cover_amalgamation`.
-/

@[expose] public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For Deligne--Mumford stacks `X` and `X'`, a morphism `g : X' ⟶ X` and an object `V` of `X_et`,
the section-pair presheaf is a sheaf of types for the étale topology of `X'_et`. -/
@[blueprint "def.stack_layer.users.relative_duality.section_pair_presheaf_sheaf"]
theorem sectionPairPresheaf_isSheaf {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') :
    Presheaf.IsSheaf (etaleTopology X'.toSchPseudofunctor)
      (sectionPairPresheaf g V hX hX') := by
  rw [CategoryTheory.isSheaf_iff_isSheaf_of_type]
  rw [etaleTopology, Precoverage.isSheaf_toGrothendieck_iff]
  intro U W f R hR
  rw [← Presieve.isSeparatedFor_and_exists_isAmalgamation_iff_isSheafFor]
  exact ⟨sectionPairPresheaf_coverSeparated g V hX hX' f R hR,
    fun x hx => sectionPairPresheaf_coverAmalgamation g V hX hX' f R hR x hx⟩

end HodgeAtoms.Stack
