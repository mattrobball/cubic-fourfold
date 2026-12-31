module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.def.chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.rational_section_pullback
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.hyperplane_carrier

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Pulling back `O(1)` on `P^(n+1)` along Oka's hyperplane is `O(1)` on `P^n`, as modules on
the scheme stacks over the field. -/
theorem rationalSectionPullbackTarget_projStack_hyperplane_O1_iso
    {K : Type} [Field K] (n : ℕ) :
    Nonempty (rationalSectionPullbackTarget
        (schemeStackMap (AlgebraicGeometry.ProjectiveSpace.hyperplane n K))
        (projStack_dm K n).1 (projStack_dm K (n + 1)).1
        (stackFiniteLocallyFree_toEtale (stackProjSpaceO1 K (n + 1)))
      ≅ stackFiniteLocallyFree_toEtale (stackProjSpaceO1 K n)) := by
  classical
  obtain ⟨ePull⟩ := stackFiniteLocallyFree_toEtale_pullback_iso
    (schemeStackMap (AlgebraicGeometry.ProjectiveSpace.hyperplane n K))
    (projStack_dm K (n + 1)).1 (projStack_dm K n).1 (stackProjSpaceO1 K (n + 1))
  obtain ⟨eCarrier⟩ := stackProjSpaceO1_hyperplane_pullback_carrier_iso (K := K) n
  obtain ⟨eModule⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso eCarrier
  exact ⟨ePull ≪≫ eModule⟩

end HodgeAtoms.Stack
