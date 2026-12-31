module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_atlas_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.Concepts.smooth_atlas_module_restriction_public.smoothStackEtaleChartComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_walk_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lift_restriction
public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)



set_option backward.isDefEq.respectTransparency false
local notation "St" => StackInGroupoids.toSchPseudofunctor


/-- The prescribed section, fold and unit cells satisfy the restriction
condition, independently of transport of the coordinate maps. -/
theorem bigJFixed_component_source {X : StackInGroupoids.{u}} {U V : Scheme.{u}}
    (a : St (schemeStack U) ⟶ St X)
    (v : V ⟶ U) (w : U ⟶ V)
    (hw : w ≫ v = 𝟙 U)
    (e : SchemeMap w ≫ SchemeMap v ≅ 𝟙 (St (schemeStack U)))
    (u : (SchemeMap (𝟙 U) : St (schemeStack U) ⟶ St (schemeStack U)) ≅ 𝟙 _) :
    let b := SchemeMap v ≫ a
    ∀ {w' : U ⟶ V} {v' : V ⟶ U} {k : U ⟶ U}
      (i : SchemeMap w' ≫ b ≅ a ≫ 𝟙 (St X))
      (r : SchemeMap v' ≫ a ≅ b ≫ 𝟙 (St X))
      (p : SchemeMap k ≫ a ≅ a ≫ 𝟙 (St X)),
    w' = w → v' = v → k = 𝟙 U →
    HEq i ((α_ (SchemeMap w) (SchemeMap v) a).symm ≪≫ whiskerRightIso e a ≪≫
      (λ_ a) ≪≫ (ρ_ a).symm) →
    HEq r (ρ_ b).symm →
    HEq p ((whiskerRightIso u a ≪≫ (λ_ a)) ≪≫ (ρ_ a).symm) →
    BigJFixedLiftRestriction (g := 𝟙 (St X)) (a := a) (b := a) (c := b) i r p := by
  intro b w' v' k i r p hw' hv' hk hi hr hp
  subst w' v' k
  cases (eq_of_heq hi).symm
  cases (eq_of_heq hr).symm
  cases (eq_of_heq hp).symm
  refine ⟨hw, (α_ (SchemeMap w) (SchemeMap v) a).symm ≪≫ whiskerRightIso e a ≪≫ (λ_ a),
    e ≪≫ u.symm, by simp only [Iso.trans_assoc], ?_⟩
  exact bigJFixed_section_unit (SchemeMap v) (SchemeMap w) a (SchemeMap (𝟙 U)) e u

end HodgeAtoms.Stack
