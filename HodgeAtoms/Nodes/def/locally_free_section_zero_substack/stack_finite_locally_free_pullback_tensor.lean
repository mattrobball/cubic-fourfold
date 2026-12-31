module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.line_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c_pullback_map_helpers.stack_finite_locally_free_carrier_iso_of_pullback_iso

/-! # Pullback of a tensor product of finite locally free modules on stacks -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The pullback of a tensor product has the same carrier as the tensor product of the
pullbacks. -/
theorem stackFiniteLocallyFree_pullback_tensor_carrierIso {Z X : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Z X) (F L : StackFiniteLocallyFreeModule X) :
    Nonempty ((stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_tensor F L)).carrier ≅
      (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p F)
        (stackFiniteLocallyFree_pullback p L)).carrier) := by
  have h := stackFiniteLocallyFree_carrierIso_of_pullbackIso
    (M₀ := stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_tensor F L))
    (M₁ := stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p F)
      (stackFiniteLocallyFree_pullback p L))
    (fun y => Iso.refl _) (fun {y' y} f => by
      rw [stackFiniteLocallyFree_trans_pullback_tensor]
      refine Iso.ext ?_
      refine (congrArg (· ≫ _) ((FiniteLocallyFreeSheaf.pullback f.base).map_id _)).trans ?_
      exact (Category.id_comp _).trans (Category.comp_id _).symm)
  obtain ⟨c, -⟩ := h
  exact ⟨c⟩

end HodgeAtoms.Stack
