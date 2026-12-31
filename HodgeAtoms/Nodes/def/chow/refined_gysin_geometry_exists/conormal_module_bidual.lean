module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A Cartesian finite locally free module on a stack and its double dual become
isomorphic after passing to the small étale site. -/
theorem stackFiniteLocallyFree_bidual_toEtale_nonempty_iso {Z : StackInGroupoids.{u}}
    (D : StackFiniteLocallyFreeModule Z) :
    Nonempty (stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D)) ≅
      stackFiniteLocallyFree_toEtale D) :=
  stackFiniteLocallyFree_toEtale_nonempty_iso (HodgeAtoms.stackFiniteLocallyFree_bidualCarrierIso D).symm

end HodgeAtoms.Stack
