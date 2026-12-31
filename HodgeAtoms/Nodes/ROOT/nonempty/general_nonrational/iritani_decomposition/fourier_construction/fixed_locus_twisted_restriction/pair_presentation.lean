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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pair_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_check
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


/-- A pair of presentation maps on a common base glues to a
presentation map from the doubled source. Both restrictions retain
the chosen source comparison. -/
theorem bigJFixed_pair_presentation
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
    (∀ i, Sigma.ι W i ≫ q = F.chartMap) →
    ∀ (hb : IsRepresentableWith (HoldsViaSome @Smooth) b)
      (hu : IsRepresentableWith (HoldsViaSome @Surjective) b),
      let src : SmoothAtlas (St Y) := ⟨∐ W,b,hb,hu⟩
      ∀ cov,
      let B : RelativeDmCotangentPresentation j := ⟨F.base,src,q,C,cov⟩
      ∃ R : RelativeDmCotangentPresentationMap G B g h e,
        R.baseMap = m ∧ HEq R.baseComm z ∧
        ∀ i, Sigma.ι W i ≫ R.sourceMap = (P i).sourceMap ∧
          ∃ D : w i ≫ SchemeMap R.sourceMap ≅ SchemeMap (P i).sourceMap,
            (α_ (w i) (SchemeMap R.sourceMap) G.source.map) ≪≫
              whiskerLeftIso (w i) R.sourceComm ≪≫ (α_ (w i) b g).symm ≪≫
              whiskerRightIso (T' i) g = whiskerRightIso D G.source.map ≪≫ (P i).sourceComm := by
  intro W w n k b q C T' Q hc hq hb hu src cov B
  obtain ⟨s,hs⟩ := bigJFixed_pair_source G.source.map F.source.map g
    (fun i => (P i).sourceMap) (fun i => (P i).sourceComm) b T'
  have hcomp : n ≫ G.chartMap = q ≫ m := by
    apply Sigma.hom_ext
    intro i
    have eq : Sigma.ι W i ≫ n = (P i).sourceMap := Sigma.ι_comp_desc (fun i => (P i).sourceMap) i
    rw [← Category.assoc, eq, ← Category.assoc, hq, (P i).chartsComm, hm]
  have H := bigJFixed_chart_check P m z hm hz b q C T' Q hc s hs
  refine ⟨⟨n,m,s,z,hcomp,?_⟩,rfl,HEq.rfl,fun i =>
    ⟨Sigma.ι_comp_desc (fun i => (P i).sourceMap) i,hs i⟩⟩
  intro k₀ l₀ p₀ q₀ cc d
  exact (bigJFixed_chart_walk_eq k₀ l₀ p₀ q₀ G.source.map b G.base.map F.base.map
    g h f j e G.chartComm C s z d).mpr (H d)

end HodgeAtoms.Stack
