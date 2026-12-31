module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_base_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_augmentation_paste_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialDegreeRingedRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api.ringedToposCotangentDescendedMap_apply
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp.api
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.representedSmoothCech
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_atlas_source_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp_base_change_paste

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDm_comp_algebraic.ringed_topos
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDm_comp_algebraic.ringed_topos_descended_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDm_comp_algebraic.kappa_comp

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.algebraicCechTotal_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.totalCechRingedSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_low
public noncomputable section

namespace HodgeAtoms
open HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1

universe u

attribute [local instance] cechSiteHasDerivedCategory
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Composition on the total sites needs no DM assumption on the
intermediate stack. Keep the comparison isomorphism of the two pullbacks. -/
theorem bigJFixed_middle_kappa
    {X S X' S' X'' S'' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {f'' : X''.toSchPseudofunctor ⟶ S''.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {A'' : RelativeDmCotangentPresentation f''}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {g' : X''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor}
    {h' : S''.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h} {e' : g' ≫ f' ≅ f'' ≫ h'}
    (hX : IsAlgebraicStack X) (hX' : IsAlgebraicStack X') (hX'' : IsAlgebraicStack X'')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') (hS'' : IsAlgebraicStack S'')
    (P : RelativeDmCotangentPresentationMap A A' g h e)
    (P' : RelativeDmCotangentPresentationMap A' A'' g' h' e') :
    let p := relativeCechSquareSourceMap hX hX'
      (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm)
      A.source A'.source P.sourceMap P.sourceComm
    let p' := relativeCechSquareSourceMap hX' hX''
      (𝟙 X'.toSchPseudofunctor) (𝟙 X''.toSchPseudofunctor)
      (stackIdentity_isRepresentable X') (stackIdentity_isRepresentable X'') g' g'
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g').trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g').symm)
      A'.source A''.source P'.sourceMap P'.sourceComm
    let pComp := relativeCechSquareSourceMap hX hX''
      (𝟙 X.toSchPseudofunctor) (𝟙 X''.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X'')
      (g'.vcomp g) (g'.vcomp g)
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g'.vcomp g)).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g'.vcomp g)).symm)
      A.source A''.source (P'.comp P).sourceMap (P'.comp P).sourceComm
    let q := relativeCechSquareSourceMap hS hS'
      (𝟙 S.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable S') h h
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm)
      A.base A'.base P.baseMap P.baseComm
    let q' := relativeCechSquareSourceMap hS' hS''
      (𝟙 S'.toSchPseudofunctor) (𝟙 S''.toSchPseudofunctor)
      (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable S'') h' h'
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h').trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h').symm)
      A'.base A''.base P'.baseMap P'.baseComm
    let qComp := relativeCechSquareSourceMap hS hS''
      (𝟙 S.toSchPseudofunctor) (𝟙 S''.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable S'')
      (h'.vcomp h) (h'.vcomp h)
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (h'.vcomp h)).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (h'.vcomp h)).symm)
      A.base A''.base (P'.comp P).baseMap (P'.comp P).baseComm
    let d := relativeCechSquareSourceMap hS hX
      (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
      A.base A.source A.chartMap A.chartComm
    let d' := relativeCechSquareSourceMap hS' hX'
      (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
      (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f'
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm)
      A'.base A'.source A'.chartMap A'.chartComm
    let d'' := relativeCechSquareSourceMap hS'' hX''
      (𝟙 S''.toSchPseudofunctor) (𝟙 X''.toSchPseudofunctor)
      (stackIdentity_isRepresentable S'') (stackIdentity_isRepresentable X'') f'' f''
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f'').trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f'').symm)
      A''.base A''.source A''.chartMap A''.chartComm
    let Fp' := CategoryTheory.Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _ (Ringed p')
    let LA := ringedToposCotangentComplex.{u + 1} (Ringed d)
    let HP := P.totalCechRingedSquare hX hX' hS hS'
    let HP' := P'.totalCechRingedSquare hX' hX'' hS' hS''
    let HPc := (P'.comp P).totalCechRingedSquare hX hX'' hS hS''
    let δP := HP.choose_spec.choose
    let δP' := HP'.choose_spec.choose
    let δc := HPc.choose_spec.choose
    let κP := ringedToposCotangentBaseChange.{u + 1} (Ringed d) (Ringed d') (Ringed q)
      (Ringed p) δP
    let κP' := ringedToposCotangentBaseChange.{u + 1} (Ringed d') (Ringed d'') (Ringed q')
      (Ringed p') δP'
    let κc := ringedToposCotangentBaseChange.{u + 1} (Ringed d) (Ringed d'') (Ringed qComp)
      (Ringed pComp) δc
    ∃ c : _ ≅ _, c.hom ≫ κc = Fp'.map κP ≫ κP' := by
  intro p p' pComp q q' qComp d d' d'' Fp' LA HP HP' HPc δP δP' δc κP κP' κc
  obtain ⟨⟨sc, hsc⟩, ⟨bc, hbc⟩⟩ := RelativeDmCotangentPresentationMap.comp_atlasCells P' P
  have hp : pComp = p' ≫ p :=
    relativeCechAtlasSource_paste hX hX'
      hX'' g g' A.source A'.source A''.source
      (k := P.sourceMap) (l := P'.sourceMap) (m := (P'.comp P).sourceMap)
      P.sourceComm P'.sourceComm (P'.comp P).sourceComm sc hsc
  have hq : qComp = q' ≫ q :=
    relativeCechAtlasSource_paste hS hS' hS'' h h' A.base A'.base A''.base
      (k := P.baseMap) (l := P'.baseMap) (m := (P'.comp P).baseMap)
      P.baseComm P'.baseComm (P'.comp P).baseComm bc hbc
  obtain ⟨σP, hσP⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_comp_iso p p' pComp hp
  obtain ⟨σQ, hσQ⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_comp_iso q q' qComp hq
  refine ⟨(ringedToposPastedPullbackComp (Ringed p) (Ringed p') (Ringed pComp) σP).app LA, ?_⟩
  exact cotangentKappaComp
    (A := representedSmoothCech X hX A.source)
    (B := representedSmoothCech X' hX' A'.source)
    (D := representedSmoothCech X'' hX'' A''.source)
    (S := representedSmoothCech S hS A.base)
    (T := representedSmoothCech S' hS' A'.base)
    (U := representedSmoothCech S'' hS'' A''.base)
    d d' d'' p p' pComp q q' qComp hp hq
    HP.choose HP'.choose HPc.choose δc δP δP' σP σQ
    HPc.choose_spec.choose_spec HP.choose_spec.choose_spec HP'.choose_spec.choose_spec
    hσP hσQ


end HodgeAtoms
