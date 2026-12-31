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


/-- Read the chart comparison of a paired map on one component
after identifying the chosen inclusion and its source cell. -/
theorem bigJFixed_pair_component {X Y : StackInGroupoids.{u}} {U V W : Scheme.{u}}
    {a : St (schemeStack U) ⟶ St X} {b : St (schemeStack V) ⟶ St Y}
    {c : St (schemeStack W) ⟶ St Y} {g : St Y ⟶ St X}
    {w : V ⟶ W} {v : W ⟶ U} {m : V ⟶ U}
    (i : SchemeMap w ≫ c ≅ b ≫ 𝟙 (St Y))
    (r : SchemeMap v ≫ a ≅ c ≫ g) (p : SchemeMap m ≫ a ≅ b ≫ g)
    (w' : V ⟶ W) (t : SchemeMap w' ≫ c ≅ b)
    (hw : w = w') (hi : HEq i (t ≪≫ (ρ_ b).symm))
    (hm : w' ≫ v = m)
    (hd : ∃ D : SchemeMap w' ≫ SchemeMap v ≅ SchemeMap m,
      (α_ (SchemeMap w') (SchemeMap v) a) ≪≫ whiskerLeftIso (SchemeMap w') r ≪≫
        (α_ (SchemeMap w') c g).symm ≪≫ whiskerRightIso t g = whiskerRightIso D a ≪≫ p) :
    BigJFixedLiftRestriction (a := a) (b := b) (c := c) (g := g) i r p := by
  subst w'
  obtain ⟨D,hD⟩ := hd
  exact ⟨hm,t,D,(eq_of_heq hi).symm,hD⟩

end HodgeAtoms.Stack
