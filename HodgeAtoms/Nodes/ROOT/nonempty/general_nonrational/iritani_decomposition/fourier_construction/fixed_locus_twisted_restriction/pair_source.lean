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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coproduct_iso
public import Mathlib.AlgebraicGeometry.Limits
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


/-- Pair the two source cells on a coproduct chart. The comparison
on either component is the given cell after the two prescribed transports. -/
theorem bigJFixed_pair_source {X Y : StackInGroupoids.{u}} {U V : Scheme.{u}}
    (a : St (schemeStack U) ⟶ St X) (b : St (schemeStack V) ⟶ St Y)
    (g : St Y ⟶ St X) (k : Bool → (V ⟶ U))
    (s : ∀ i, SchemeMap (k i) ≫ a ≅ b ≫ g) :
    let W := fun _ : Bool => V
    let m : ∐ W ⟶ U := Sigma.desc k
    let p : St (schemeStack (∐ W)) ⟶ St (schemeStack U) := SchemeMap m
    let w (i : Bool) : St (schemeStack V) ⟶ St (schemeStack (∐ W)) := SchemeMap (Sigma.ι W i)
    ∀ (b' : St (schemeStack (∐ W)) ⟶ St Y) (T : ∀ i, w i ≫ b' ≅ b),
    ∃ z : p ≫ a ≅ b' ≫ g, ∀ i, ∃ D : w i ≫ p ≅ SchemeMap (k i),
      (α_ (w i) p a) ≪≫ whiskerLeftIso (w i) z ≪≫ (α_ (w i) b' g).symm ≪≫
        whiskerRightIso (T i) g = whiskerRightIso D a ≪≫ s i := by
  intro W m p w b' T
  let D (i : Bool) : w i ≫ p ≅ SchemeMap (k i) :=
    (Pseudofunctor.ofPresheafMapComp (yoneda.map (Sigma.ι W i)) (yoneda.map m)).symm ≪≫
    eqToIso (congrArg (fun l => HodgeAtoms.Stack.ofPresheafHom l)
      ((yoneda.map_comp (Sigma.ι W i) m).symm.trans
        (congrArg yoneda.map (Sigma.ι_comp_desc k i))))
  let c (i : Bool) : w i ≫ p ≫ a ≅ w i ≫ b' ≫ g :=
    (α_ (w i) p a).symm ≪≫ whiskerRightIso (D i) a ≪≫ s i ≪≫
      (whiskerRightIso (T i) g).symm ≪≫ (α_ (w i) b' g)
  obtain ⟨z,hz⟩ := bigJFixed_coproduct_iso X W (p ≫ a) (b' ≫ g) c
  refine ⟨z, fun i => ⟨D i, ?_⟩⟩
  have h : whiskerLeftIso (w i) z = c i := hz i
  rw [h]
  simp [c]

end HodgeAtoms.Stack
