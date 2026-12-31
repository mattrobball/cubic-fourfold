module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.weight_sum_dual
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.atlas_weight_factors
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.split_sum
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.dual_biprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_dual_to_etale_of_carrier_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback_map_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pullback_exact

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- A finite decomposition of the dual gives a decomposition of the original bundle after
pullback, with each factor dualized and pulled back. -/
theorem pullback_dual_foldr_carrierIso {Z W : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom W Z) (B : StackFiniteLocallyFreeModule Z)
    {ι : Type*} (K : ι → StackFiniteLocallyFreeModule Z) (L : ι → StackFiniteLocallyFreeModule W)
    (h : ∀ i, Nonempty ((stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual
      (K i))).carrier ≅ (L i).carrier))
    (l : List ι) (e : (stackFiniteLocallyFree_dual B).carrier ≅
      ((l.map K).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero Z)).carrier) :
    Nonempty ((stackFiniteLocallyFree_pullback p B).carrier ≅
      ((l.map L).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero W)).carrier) := by
  obtain ⟨φ, hφ⟩ := stackFiniteLocallyFree_pullbackIso_of_carrier_iso e
  obtain ⟨d⟩ := stackFiniteLocallyFree_dual_carrierIso_of_pullbackIso φ hφ
  suffices aux : ∀ a : List ι, Nonempty ((stackFiniteLocallyFree_pullback p
      (stackFiniteLocallyFree_dual ((a.map K).foldr stackFiniteLocallyFree_biprod
        (stackFiniteLocallyFree_zero Z)))).carrier ≅
      ((a.map L).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero W)).carrier) from
    ⟨stackFiniteLocallyFree_pullbackCarrierIso p (stackFiniteLocallyFree_bidualCarrierIso B ≪≫ d)
      ≪≫ (aux l).some⟩
  intro a
  induction a with
  | nil =>
    have hz := stackFiniteLocallyFree_zero_isZero_carrier Z
    have hp : IsZero (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_zero Z)).carrier := by
      apply (IsZero.iff_id_eq_zero _).mpr
      rw [← stackFiniteLocallyFree_pullbackMap_id, hz.eq_of_src (𝟙 _) 0,
        stackFiniteLocallyFree_pullbackMap_zero]
    exact ⟨stackFiniteLocallyFree_pullbackCarrierIso p
      (stackFiniteLocallyFree_dual_zero_carrierIso (Z := Z)).some ≪≫
      hp.iso (stackFiniteLocallyFree_zero_isZero_carrier W)⟩
  | cons i a ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact ⟨stackFiniteLocallyFree_pullbackCarrierIso p
      (stackFiniteLocallyFree_dual_biprod_carrierIso _ _).some ≪≫
      (stackFiniteLocallyFree_pullback_biprod p _ _).some ≪≫
      (stackFiniteLocallyFree_biprod_carrierIso_of_carrierIso (h i) ih).some⟩

end HodgeAtoms
