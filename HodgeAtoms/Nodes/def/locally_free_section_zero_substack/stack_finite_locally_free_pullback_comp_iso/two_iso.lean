module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pulling a finite locally free module back in two steps is pulling it back along any map
isomorphic to the composite. -/
theorem stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso {X Y Z : StackInGroupoids.{u}}
    (a : StackInGroupoids.Hom X Y) (b : StackInGroupoids.Hom Y Z) (c : StackInGroupoids.Hom X Z)
    (σ : @Iso _ Pseudofunctor.StrongTrans.homCategory (a.vcomp b) c)
    (E : StackFiniteLocallyFreeModule Z) :
    Nonempty ((stackFiniteLocallyFree_pullback a (stackFiniteLocallyFree_pullback b E)).carrier ≅
      (stackFiniteLocallyFree_pullback c E).carrier) := by
  obtain ⟨e⟩ := pullback_carrier_iso_of_modification σ E
  exact ⟨stackFiniteLocallyFree_pullbackCompIso a b E ≪≫ e.symm⟩

end HodgeAtoms.Stack
