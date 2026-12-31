module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_pullback_dual_carrier_iso
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- Cartesian pullback commutes with Cartesian duality after passing to small
étale realizations: the realization of the pullback of the dual Cartesian module
is isomorphic to the realization of the dual of the pulled-back Cartesian module. -/
@[blueprint "stackFiniteLocallyFree_pullback_dual_toEtale_iso"]
theorem stackFiniteLocallyFree_pullback_dual_toEtale_iso {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (M : StackFiniteLocallyFreeModule X) :
    Nonempty (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_dual M)) ≅
      stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback g M))) := by
  obtain ⟨hcarrier⟩ := stackFiniteLocallyFree_pullback_dual_carrierIso g M
  refine ⟨⟨stackFiniteLocallyFree_toEtaleMap hcarrier.hom,
    stackFiniteLocallyFree_toEtaleMap hcarrier.inv, ?_, ?_⟩⟩
  · rw [← stackFiniteLocallyFree_toEtaleMap_comp, hcarrier.hom_inv_id,
      stackFiniteLocallyFree_toEtaleMap_id]
  · rw [← stackFiniteLocallyFree_toEtaleMap_comp, hcarrier.inv_hom_id,
      stackFiniteLocallyFree_toEtaleMap_id]

end HodgeAtoms.Stack
