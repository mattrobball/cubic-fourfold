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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fold_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pair_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pair_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.refine_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.refine_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_cell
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


/-- Two lifts with equal base comparison factor through one common
presentation. Both sections split a single fold, with commuting source cells. -/
theorem bigJFixed_double_presentation
    {X Y S T : StackInGroupoids.{u}}
    {f : St X ⟶ St S} {j : St Y ⟶ St T}
    {G : RelativeDmCotangentPresentation f} {F : RelativeDmCotangentPresentation j}
    {g : St Y ⟶ St X} {h : St T ⟶ St S} {e : g ≫ f ≅ j ≫ h}
    (P : Bool → RelativeDmCotangentPresentationMap G F g h e)
    (m : F.base.U ⟶ G.base.U) (z : SchemeMap m ≫ G.base.map ≅ F.base.map ≫ h)
    (hm : ∀ i, (P i).baseMap = m) (hz : ∀ i, HEq (P i).baseComm z) :
    let u : (SchemeMap (𝟙 F.base.U) : St (schemeStack F.base.U) ⟶ St (schemeStack F.base.U)) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id F.base.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj F.base.U)
    let Z := whiskerRightIso u F.base.map ≪≫ (leftUnitor (B := SchPseudofunctor.{u}) F.base.map) ≪≫
      (rightUnitor (B := SchPseudofunctor.{u}) F.base.map).symm
    let c := (λ_ j) ≪≫ (ρ_ j).symm
    ∃ (src : SmoothAtlas (St Y)) (n : src.U ⟶ F.base.U)
      (C : SchemeMap n ≫ F.base.map ≅ src.map ≫ j), ∃ cov,
      let B : RelativeDmCotangentPresentation j := ⟨F.base,src,n,C,cov⟩
      ∃ (R : RelativeDmCotangentPresentationMap F B (𝟙 (St Y)) (𝟙 (St T)) c)
        (I : Bool → RelativeDmCotangentPresentationMap B F (𝟙 (St Y)) (𝟙 (St T)) c)
        (J : RelativeDmCotangentPresentationMap F F (𝟙 (St Y)) (𝟙 (St T)) c)
        (L : RelativeDmCotangentPresentationMap G B g h e),
        R.baseMap = 𝟙 F.base.U ∧ HEq R.baseComm Z ∧
        J.baseMap = 𝟙 F.base.U ∧ HEq J.baseComm Z ∧ L.baseMap = m ∧ HEq L.baseComm z ∧
        ∀ i, (I i).baseMap = 𝟙 F.base.U ∧ HEq (I i).baseComm Z ∧
          BigJFixedLiftRestriction (X := Y) (Y := Y) (g := 𝟙 (St Y)) (a := F.source.map)
            (b := F.source.map) (c := B.source.map) (I i).sourceComm R.sourceComm J.sourceComm ∧
          BigJFixedLiftRestriction (X := X) (Y := Y) (g := g) (a := G.source.map)
            (b := F.source.map) (c := B.source.map) (I i).sourceComm L.sourceComm (P i).sourceComm := by
  intro u Z c
  let U := fun _ : Bool => F.source.U
  let v : ∐ U ⟶ F.source.U := Sigma.desc (fun _ => 𝟙 F.source.U)
  let p : St (schemeStack (∐ U)) ⟶ St (schemeStack F.source.U) := SchemeMap v
  let d : SchemeMap (v ≫ F.chartMap) ≅ p ≫ SchemeMap F.chartMap :=
    eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
      (yoneda.map_comp v F.chartMap)) ≪≫ Pseudofunctor.ofPresheafMapComp
        (yoneda.map v) (yoneda.map F.chartMap)
  let a := whiskerRightIso d F.base.map ≪≫ (α_ p (SchemeMap F.chartMap) F.base.map) ≪≫
    whiskerLeftIso p F.chartComm ≪≫ (α_ p F.source.map j).symm
  obtain ⟨hs,hu,cov,R,I,hr,hr',hrv,hrt,hI⟩ := bigJFixed_fold_lift F
  let src : SmoothAtlas (St Y) := ⟨∐ U,p ≫ F.source.map,hs,hu⟩
  let B : RelativeDmCotangentPresentation j := ⟨F.base,src,v ≫ F.chartMap,a,cov⟩
  let w (i : Bool) : St (schemeStack F.source.U) ⟶ St (schemeStack (∐ U)) := SchemeMap (Sigma.ι U i)
  choose E hE using fun i => (hI i).2.2.2
  let t (i : Bool) := (α_ (w i) p F.source.map).symm ≪≫ whiskerRightIso (E i) F.source.map ≪≫
    (leftUnitor (B := SchPseudofunctor.{u}) F.source.map)
  let Q (i : Bool) := whiskerLeftIso (w i) d ≪≫ (α_ (w i) p (SchemeMap F.chartMap)).symm ≪≫
    whiskerRightIso (E i) (SchemeMap F.chartMap) ≪≫ (λ_ (SchemeMap F.chartMap))
  have hv (i : Bool) : Sigma.ι U i ≫ v = 𝟙 F.source.U :=
    Sigma.ι_comp_desc (fun _ : Bool => 𝟙 F.source.U) i
  obtain ⟨L,hl,hl',hL⟩ := bigJFixed_pair_presentation P m z hm hz (p ≫ F.source.map)
    (v ≫ F.chartMap) a t Q (fun i => bigJFixed_section_cell p (w i) _ (SchemeMap F.chartMap)
      F.source.map F.base.map j F.chartComm d (E i))
    (fun i => by rw [← Category.assoc, hv, Category.id_comp]) hs hu cov
  let k : (SchemeMap (𝟙 F.source.U) : St (schemeStack F.source.U) ⟶ St (schemeStack F.source.U)) ≅ 𝟙 _ :=
    eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
      (yoneda.map_id F.source.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj F.source.U)
  obtain ⟨J,hj,hj',hjv,hjt⟩ := bigJFixed_refine_lift F F rfl _ F.chartComm HEq.rfl HEq.rfl (𝟙 F.source.U)
    _ (Category.id_comp _) _ (bigJFixed_refine_unit _ (SchemeMap F.chartMap) F.source.map
      F.base.map j F.chartComm k)
  refine ⟨src,_,a,cov,R,I,J,L,hr,hr',hj,hj',hl,hl',fun i =>
    ⟨(hI i).1,(hI i).2.1,?_,?_⟩⟩
  · exact bigJFixed_component_source F.source.map v (Sigma.ι U i) (hv i) (E i) k
      (I i).sourceComm R.sourceComm J.sourceComm (hI i).2.2.1 hrv hjv (hE i) hrt hjt
  · have he : HEq (I i).sourceComm (t i ≪≫ (rightUnitor (B := SchPseudofunctor.{u}) F.source.map).symm) := by
      simpa only [t,Iso.trans_assoc] using hE i
    exact bigJFixed_pair_component (X := X) (Y := Y) (g := g) (a := G.source.map)
      (b := F.source.map) (c := B.source.map) (I i).sourceComm L.sourceComm (P i).sourceComm
      (Sigma.ι U i) (t i) (hI i).2.2.1 he (hL i).1 (hL i).2

end HodgeAtoms.Stack
