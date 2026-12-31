module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_truncated_virtual_class
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_weight_zero_morphism
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.movingWeightBundle_topChernCap_isUnit_of_surj
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_surj.main
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_bundle
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.foldr_biprod
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.rank_summand
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.weight_sum_dual
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation_public.torsorQuotientCoconeDescent
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.dual_biprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_dual_to_etale_of_carrier_iso
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.split_modules
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Base" k:max => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))

/-- A summand of a bundle whose dual is, up to a complement, a given bundle is itself a summand of
that bundle. -/
theorem exists_biprod_iso_of_dual_summand {Z : StackInGroupoids.{0}}
    (N C S S' : StackFiniteLocallyFreeModule Z)
    (e : (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_dual N) C).carrier ≅ S.carrier)
    (d : (stackFiniteLocallyFree_dual S).carrier ≅ S'.carrier) :
    ∃ C' : StackFiniteLocallyFreeModule Z,
      Nonempty ((stackFiniteLocallyFree_biprod N C').carrier ≅ S'.carrier) := by
  let B := stackFiniteLocallyFree_dual N
  let B' := stackFiniteLocallyFree_dual B
  let C' := stackFiniteLocallyFree_dual C
  obtain ⟨φ, hφ⟩ := stackFiniteLocallyFree_pullbackIso_of_carrier_iso e
  obtain ⟨a⟩ := stackFiniteLocallyFree_dual_carrierIso_of_pullbackIso φ hφ
  obtain ⟨b⟩ := stackFiniteLocallyFree_dual_biprod_carrierIso B C
  let g : (stackFiniteLocallyFree_biprod B' C').carrier ≅ S'.carrier := b.symm ≪≫ a ≪≫ d
  let β : N.carrier ≅ B'.carrier := stackFiniteLocallyFree_bidualCarrierIso N
  obtain ⟨ψ, h₁, -⟩ := stackFiniteLocallyFree_biprod_exists_lift B' C' (𝟙 B'.carrier) 0
  refine exists_biprod_iso_of_retract N S' (β.hom ≫ ψ ≫ g.hom)
    (g.inv ≫ stackFiniteLocallyFree_biprod_fst B' C' ≫ β.inv) ?_
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc ψ, h₁, Category.id_comp, β.hom_inv_id]

end HodgeAtoms
