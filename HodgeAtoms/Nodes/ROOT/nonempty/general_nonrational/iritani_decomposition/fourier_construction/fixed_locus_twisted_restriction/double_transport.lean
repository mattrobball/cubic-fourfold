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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.double_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fold_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comp_identity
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



/-- Both given lifts and the unit presentation lift are recovered
by composition with each inclusion and transport along unitors. -/
theorem bigJFixed_double_transport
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

          ((I i).comp R).transport (λ_ (𝟙 (St Y))) (λ_ (𝟙 (St T))) c (bigJFixed_fold_unitor c) = J ∧
          ((I i).comp L).transport (λ_ g) (λ_ h) e (bigJFixed_fold_unitor e) = P i := by
  intro u Z c
  obtain ⟨src,n,C,cov,R,I,J,L,hr,hr',hj,hj',hl,hl',hI⟩ :=
    bigJFixed_double_presentation P m z hm hz
  refine ⟨src,n,C,cov,R,I,J,L,hr,hr',hj,hj',hl,hl',?_⟩
  intro i
  obtain ⟨hi,hi',⟨_,t,d,ht,hd⟩,⟨_,t',d',ht',hd'⟩⟩ := hI i
  refine ⟨hi,hi',?_,?_⟩
  · obtain ⟨_,U,E,hU,hE⟩ := bigJFixed_fold_base F.base F.base (𝟙 _) Z
      (I i).baseMap R.baseMap J.baseMap (I i).baseComm R.baseComm J.baseComm
      hi hr hj hr' hj' hi'
    exact bigJFixed_comp_identity (I i) R J t d ht hd U E hU hE
  · obtain ⟨_,U,E,hU,hE⟩ := bigJFixed_fold_base G.base F.base m z
      (I i).baseMap L.baseMap (P i).baseMap (I i).baseComm L.baseComm (P i).baseComm
      hi hl (hm i) hl' (hz i) hi'
    exact bigJFixed_comp_identity (I i) L (P i) t' d' ht' hd' U E hU hE

end HodgeAtoms.Stack
