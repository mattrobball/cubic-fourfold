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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_walk_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coproduct_injective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_path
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


/-- Verify the chart equation for a pair of lifts by restricting
to both copies of the original atlas. -/
theorem bigJFixed_chart_check
    {X Y S T : StackInGroupoids.{u}}
    {f : St X ⟶ St S} {j : St Y ⟶ St T}
    {G : RelativeDmCotangentPresentation f} {F : RelativeDmCotangentPresentation j}
    {g : St Y ⟶ St X} {h : St T ⟶ St S} {e : g ≫ f ≅ j ≫ h}
    (P : Bool → RelativeDmCotangentPresentationMap G F g h e)
    (m : F.base.U ⟶ G.base.U) (z : SchemeMap m ≫ G.base.map ≅ F.base.map ≫ h)
    (hm : ∀ i, (P i).baseMap = m) (hz : ∀ i, HEq (P i).baseComm z) :
    let W := fun _ : Bool => F.source.U
    let w (i : Bool) : St (schemeStack F.source.U) ⟶ St (schemeStack (∐ W)) :=
      SchemeMap (Sigma.ι W i)
    let n : ∐ W ⟶ G.source.U := Sigma.desc (fun i => (P i).sourceMap)
    let k : St (schemeStack (∐ W)) ⟶ St (schemeStack G.source.U) := SchemeMap n
    ∀ (b : St (schemeStack (∐ W)) ⟶ St Y) (q : ∐ W ⟶ F.base.U)
      (C : SchemeMap q ≫ F.base.map ≅ b ≫ j)
      (T' : ∀ i, w i ≫ b ≅ F.source.map)
      (Q : ∀ i, w i ≫ SchemeMap q ≅ SchemeMap F.chartMap),
    (∀ i, (α_ (w i) (SchemeMap q) F.base.map) ≪≫ whiskerLeftIso (w i) C ≪≫
        (α_ (w i) b j).symm ≪≫ whiskerRightIso (T' i) j =
        whiskerRightIso (Q i) F.base.map ≪≫ F.chartComm) →
    ∀ (s : k ≫ G.source.map ≅ b ≫ g),
    (∀ i, ∃ D : w i ≫ k ≅ SchemeMap (P i).sourceMap,
      (α_ (w i) k G.source.map) ≪≫ whiskerLeftIso (w i) s ≪≫ (α_ (w i) b g).symm ≪≫
        whiskerRightIso (T' i) g = whiskerRightIso D G.source.map ≪≫ (P i).sourceComm) →
    ∀ d : SchemeMap q ≫ SchemeMap m ≅ k ≫ SchemeMap G.chartMap,
      bigJFixed_chart_compatible k (SchemeMap m) (SchemeMap G.chartMap) (SchemeMap q)
        G.source.map b G.base.map F.base.map g h f j e G.chartComm C s z d := by
  intro W w n k b q C T' Q hc s hs d
  apply bigJFixed_coproduct_injective S W
    (k ≫ SchemeMap G.chartMap ≫ G.base.map) (SchemeMap q ≫ SchemeMap m ≫ G.base.map)
  intro i
  obtain ⟨D,hD⟩ := hs i
  obtain ⟨d',hd'⟩ := bigJFixed_chart_path (P i) m z (hm i) (hz i)
  exact bigJFixed_chart_walk_restrict k (SchemeMap m) (SchemeMap G.chartMap) (SchemeMap q)
    G.source.map b G.base.map F.base.map g h f j e G.chartComm C s z d
    (w i) D (T' i) (Q i) (P i).sourceComm F.chartComm d' hD (hc i)
    (iso_to_schemeStack_eq (S := schemeStack F.source.U) (T := G.base.U) _ _) hd'

end HodgeAtoms.Stack
