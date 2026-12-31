module

public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.presentation_lemmas
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_alt_clopen_chern

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms

/-- The empty sum has zero small étale realization, also after changing scalars. -/
theorem bigJFixed_zero_etale (Z : StackInGroupoids.{0}) :
    IsZero (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_zero Z)) ∧
    IsZero ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_zero Z))) := by
  obtain ⟨e⟩ := stackFiniteLocallyFree_zero_carrierIso_limit Z
  have hz : IsZero (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_zero Z)) := by
    apply stackFiniteLocallyFree_toEtale_isZero_of_carrier_isZero
    refine IsZero.of_iso ?_ e
    rw [IsZero.iff_id_eq_zero]
    apply limit.hom_ext
    intro j
    exact isEmptyElim j
  exact ⟨hz, (SheafOfModules.restrictScalars (structureSheafComparison Z).hom).map_isZero hz⟩

end HodgeAtoms
