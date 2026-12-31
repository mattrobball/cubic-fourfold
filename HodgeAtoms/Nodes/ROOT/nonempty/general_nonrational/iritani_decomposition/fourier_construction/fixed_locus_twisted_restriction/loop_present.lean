module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_atlas_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_module_restriction_public.smoothStackEtaleChartComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.unit_cell
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_regular_dm
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_lift
public import HodgeAtoms.Nodes.def.stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_atlas
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.closed_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change

public section
namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans



attribute [local instance] CategoryTheory.uliftCategory

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
set_option cleanup.letToHave false in
/-- Lift the chart to an arbitrary Deligne–Mumford source, retaining an étale
cover for the relative presentation over the intermediate stack. -/
theorem bigJFixed_loop_present
    {X X' S : StackInGroupoids.{0}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation f) (i : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hi : IsDeligneMumford X')
    (e : i ≫ f ≅ f' ≫ 𝟙 S.toSchPseudofunctor) :
    let u : (SchemeMap (𝟙 A.base.U) :
        (schemeStack A.base.U).toSchPseudofunctor ⟶ (schemeStack A.base.U).toSchPseudofunctor) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id A.base.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj A.base.U)
    let ep := Bicategory.whiskerRightIso u A.base.map ≪≫
      (Bicategory.leftUnitor (a := (schemeStack A.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) A.base.map) ≪≫ (Bicategory.rightUnitor (a := (schemeStack A.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) A.base.map).symm
    ∃ (B : RelativeDmCotangentPresentation f')
      (P : RelativeDmCotangentPresentationMap A B (i) (𝟙 S.toSchPseudofunctor) e)
      (hB : B.base = A.base),
      P.baseMap = eqToHom (congrArg SmoothAtlas.U hB) ∧ HEq P.baseComm ep ∧
      ∃ (r : (schemeStack B.source.U).toSchPseudofunctor ⟶
        (twoFibreProductStack i A.source.map).toSchPseudofunctor)
      (ex : r ≫ TauCeti.Stack.twoFiberProduct.fst.{0 + 1, 0} i A.source.map ≅ B.source.map)
      (es : r ≫ TauCeti.Stack.twoFiberProduct.snd.{0 + 1, 0} i A.source.map ≅
        SchemeMap P.sourceMap),
      Bicategory.whiskerRightIso ex i ≪≫ P.sourceComm.symm =
        Bicategory.associator r (TauCeti.Stack.twoFiberProduct.fst.{0 + 1, 0} i A.source.map) i ≪≫
          Bicategory.whiskerLeftIso r (twoFibreProductComm.{0, 0 + 1} i A.source.map) ≪≫
            (Bicategory.associator r (TauCeti.Stack.twoFiberProduct.snd.{0 + 1, 0} i A.source.map) A.source.map).symm ≪≫
              Bicategory.whiskerRightIso es A.source.map ∧
      IsRepresentableWith (HoldsViaSome @Etale) r ∧
      IsRepresentableWith (HoldsViaSome @Surjective) r := by
  intro u ep
  let c := A.base
  let p := 𝟙 A.base.U
  let h := 𝟙 S.toSchPseudofunctor
  let g : (X').toSchPseudofunctor ⟶ (X).toSchPseudofunctor := i
  rcases A.etaleCover with ⟨rA, exA, esA, hAcoh, hrAEtale, hrASurj⟩
  let Z : StackInGroupoids.{0} := twoFibreProductStack f' c.map
  let πX' : Z.toSchPseudofunctor ⟶ (X').toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst.{1, 0} f' c.map
  let πW : Z.toSchPseudofunctor ⟶ (schemeStack c.U).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} f' c.map
  let θZ : πX' ≫ f' ≅ πW ≫ c.map := twoFibreProductComm.{0, 1} f' c.map
  obtain ⟨φ1, e1, e2, hφ1_coh, hcart⟩ := bigJFixed_loop_lift (X := X) (X' := X') (S := S) (W := schemeStack c.U) f f' c.map g e (SchemeMap p) u

  have hZ := twoFibreProductStack_isDeligneMumford_smoothAtlas hi f' c
  obtain ⟨V,j,rB,γ1',hrBEtale,hrBSurj,cov⟩ := bigJFixed_loop_atlas hZ exA hcart hrAEtale hrASurj
  obtain ⟨k1,hj⟩ : ∃ k : V ⟶ A.source.U, SchemeMap k = j :=
    ⟨_,schemeStackMap_preimage_homOfStrongTrans (W := V) (S := A.source.U) j⟩
  subst j
  have hπX'Smooth : IsRepresentableWith (HoldsViaSome @Smooth) πX' :=
    twoFibreProductFst_isRepresentableWith f' c.map c.isSmooth
  have hπX'Surj : IsRepresentableWith (HoldsViaSome @Surjective) πX' :=
    twoFibreProductFst_isRepresentableWith f' c.map c.isSurjective
  have hBsrcSmooth : IsRepresentableWith (HoldsViaSome @Smooth) (rB ≫ πX') :=
    smoothStackEtaleChartComp πX' hπX'Smooth ⟨AlgSpace.ofScheme.obj V, rB, hrBEtale⟩
  have hBsrcSurj : IsRepresentableWith (HoldsViaSome @Surjective) (rB ≫ πX') :=
    compositionRepresentableSurjective rB πX' hrBEtale hrBSurj hπX'Surj
  let Bsrc : SmoothAtlas (X').toSchPseudofunctor := ⟨V, rB ≫ πX', hBsrcSmooth, hBsrcSurj⟩
  let m : V ⟶ c.U := yoneda.preimage
    (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj c.U) (rB ≫ πW))
  let esB : rB ≫ πW ≅ SchemeMap m := eqToIso
    (schemeStackMap_preimage_homOfStrongTrans (W := V) (S := c.U) (rB ≫ πW)).symm
  let BchartComm : (SchemeMap m : (schemeStack V).toSchPseudofunctor ⟶
      (schemeStack c.U).toSchPseudofunctor) ≫ c.map ≅ Bsrc.map ≫ f' :=
    ((α_ rB πX' f') ≪≫ Bicategory.whiskerLeftIso rB θZ ≪≫
      (α_ rB πW c.map).symm ≪≫ Bicategory.whiskerRightIso esB c.map).symm
  let B : RelativeDmCotangentPresentation f' :=
    { base := c
      source := Bsrc
      chartMap := m
      chartComm := BchartComm
      etaleCover := ⟨rB, Iso.refl _, esB, by
        apply Iso.ext
        change (Iso.refl (rB ≫ πX') ▷ᵢ f').hom ≫ BchartComm.inv = _
        rw [Bicategory.whiskerRightIso_hom, Iso.refl_hom, Bicategory.id_whiskerRight]
        exact Category.id_comp _, hrBEtale, hrBSurj⟩ }

  let mapA_sourceComm : (SchemeMap k1 : (schemeStack V).toSchPseudofunctor ⟶
      (schemeStack A.source.U).toSchPseudofunctor) ≫ A.source.map ≅ B.source.map ≫ g :=
    Bicategory.whiskerLeftIso (SchemeMap k1) exA.symm ≪≫
      (α_ (SchemeMap k1) rA (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f A.base.map)).symm ≪≫
      Bicategory.whiskerRightIso γ1' (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f A.base.map) ≪≫
      (α_ rB φ1 (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f A.base.map)) ≪≫
      Bicategory.whiskerLeftIso rB e1 ≪≫
      (α_ rB πX' g).symm
  have hmapA_chartsComm : k1 ≫ A.chartMap = m ≫ p := by
    exact relativeDmCotangent_chartComm_of_lift (Z := Z) (E := twoFibreProductStack f A.base.map)
      k1 A.chartMap m p rA rB φ1 _ πW esA esB γ1' e2
  let mapA : RelativeDmCotangentPresentationMap
      (X := X) (S := S) (X' := X') (S' := S) A B g h e :=
    { sourceMap := k1
      baseMap := p
      sourceComm := mapA_sourceComm
      baseComm := ep
      chartsComm := hmapA_chartsComm
      coherent :=
        relativeDmCotangent_mapA_coherent A c p g h e ep rA exA esA hAcoh φ1 e1 e2 hφ1_coh
          rB m esB k1 γ1' hmapA_chartsComm mapA_sourceComm rfl BchartComm rfl }
  exact ⟨B, mapA, rfl, rfl, HEq.rfl, cov⟩

end HodgeAtoms.Stack
