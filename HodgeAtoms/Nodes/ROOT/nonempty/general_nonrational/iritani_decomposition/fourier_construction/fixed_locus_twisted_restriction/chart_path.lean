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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_compatible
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


/-- A lift of a square satisfies the right-associated chart identity
with any prescribed, equal representation of its base comparison. -/
theorem bigJFixed_chart_path
    {X Y S T : StackInGroupoids.{u}}
    {f : St X ⟶ St S} {j : St Y ⟶ St T}
    {G : RelativeDmCotangentPresentation f} {F : RelativeDmCotangentPresentation j}
    {g : St Y ⟶ St X} {h : St T ⟶ St S} {e : g ≫ f ≅ j ≫ h}
    (P : RelativeDmCotangentPresentationMap G F g h e)
    (m : F.base.U ⟶ G.base.U) (z : SchemeMap m ≫ G.base.map ≅ F.base.map ≫ h)
    (hm : P.baseMap = m) (hz : HEq P.baseComm z) :
    let k := SchemeMap P.sourceMap
    let l := SchemeMap m
    let p := SchemeMap G.chartMap
    let q := SchemeMap F.chartMap
    let b := F.source.map
    let r := G.base.map
    ∃ d : q ≫ l ≅ k ≫ p,
      bigJFixed_chart_compatible k l p q G.source.map b r F.base.map g h f j e
        G.chartComm F.chartComm P.sourceComm z d := by
  subst m
  cases eq_of_heq hz
  have hh := P.coherent
  let cc : yoneda.map F.chartMap ≫ yoneda.map P.baseMap =
      yoneda.map P.sourceMap ≫ yoneda.map G.chartMap := by
    simp only [← Functor.map_comp, P.chartsComm]
  let d := (Pseudofunctor.ofPresheafMapComp
    (yoneda.map F.chartMap) (yoneda.map P.baseMap)).symm ≪≫
    eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s) cc) ≪≫
    Pseudofunctor.ofPresheafMapComp (yoneda.map P.sourceMap) (yoneda.map G.chartMap)
  exact ⟨d, (bigJFixed_chart_walk_eq (SchemeMap P.sourceMap) (SchemeMap P.baseMap)
    (SchemeMap G.chartMap) (SchemeMap F.chartMap) G.source.map F.source.map G.base.map
    F.base.map g h f j e G.chartComm F.chartComm P.sourceComm P.baseComm d).mp hh⟩

end HodgeAtoms.Stack
