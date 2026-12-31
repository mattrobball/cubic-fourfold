module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_etale_chart_public.sectionOrderChartEtale
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization_public.sectionOrderChartTrivialization
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.exists_unit_eq_chart_ratio.whole_inclusion_isRepresentableEtale
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
import HodgeAtoms.Nodes.«def».chow.unit_trivializationGeneratorRationalUnit_self
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import TauCeti.AlgebraicGeometry.Modules.RationalFunctions

public section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

@[blueprint "exists_unit_eq_chart_ratio.chart_eval_eq_trivialization_ratio"]
theorem chart_eval_eq_trivialization_ratio
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor) M]
    (t₁ t₂ : rationalSection a.source.X M)
    (ht₁ : t₁ ≠ zeroRationalSection a.source.X M)
    (ht₂ : t₂ ≠ zeroRationalSection a.source.X M)
    (r₁ r₂ : rationalSectionRepresentative a.source.X M)
    (hr₁ : rationalSection.mk r₁ = t₁)
    (hr₂ : rationalSection.mk r₂ = t₂)
    (r : rationalSectionRepresentative a.source.X
      (SheafOfModules.unit (structureSheaf a.source.X.toSchPseudofunctor)))
    (hr_sub : r.denseOpen.val ⊆ r₁.denseOpen.val ∩ r₂.denseOpen.val)
    (hr_eq : ∀ (S : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor)
      (hS : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ S.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g.hom) S.v) t ∈ r.denseOpen.val)
      (hS₁ : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ S.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g.hom) S.v) t ∈ r₁.denseOpen.val)
      (hS₂ : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ S.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g.hom) S.v) t ∈ r₂.denseOpen.val),
      (show M.val.obj (op S) from r₁.sectionData.val (op ⟨S, hS₁⟩)) =
        (show (structureSheaf a.source.X.toSchPseudofunctor).obj.obj (op S) from
          r.sectionData.val (op ⟨S, hS⟩)) •
          (show M.val.obj (op S) from r₂.sectionData.val (op ⟨S, hS₂⟩)))
    (hV_int : IsIntegral (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1)
    (U_V : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
    (i_V : U_V.1 ⟶ (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1) [IsOpenImmersion i_V]
    (s_lam : globalFunctions (yoneda.obj U_V.1))
    (lam : (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.functionField)
    (hlam_eq : letI : Nonempty U_V.1 := U_V.2.2
      letI : Nonempty i_V.opensRange :=
        Nonempty.map (fun x : U_V.1 =>
          (⟨i_V x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i_V.opensRange)) U_V.2.2
      lam = (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.germToFunctionField i_V.opensRange
        ((IsOpenImmersion.ΓIsoTop i_V).hom (representedGlobalSectionsEvaluation U_V.1 s_lam)))
    (B_W : {s : Set (dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack) s ∧
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack) s})
    (hB_W_sub : ∀ (T : Scheme.{u})
      (pW : StackInGroupoids.Hom (schemeStack T) a.sourceWhole.W.toStack)
      (hpW : IsRepresentableWith (HoldsViaSome @Etale) pW)
      (hB : ∀ (T' : Scheme.{u}) (g : AlgSpace.ofScheme.obj T' ⟶ AlgSpace.ofScheme.obj T) (t : T'),
        dmFiniteTypeProperStacks.pointOfScheme a.sourceWhole.W.toStack T'
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) pW) t ∈ B_W.val),
      ∃ (ψ : T ⟶ U_V.1)
        (hX_mem : ∀ (T' : Scheme.{u}) (g : AlgSpace.ofScheme.obj T' ⟶ AlgSpace.ofScheme.obj T) (t : T'),
          dmFiniteTypeProperStacks.pointOfScheme a.source.X T'
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)
              (pW.vcomp (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left)) t ∈ r.denseOpen.val),
        yoneda.map (ψ ≫ i_V) ≫ (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.2.1 =
          homOfStrongTrans (pW.vcomp (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.1.left) ∧
        let S_X : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor :=
          ⟨AlgSpace.ofScheme.obj T,
            pW.vcomp (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left,
            HodgeAtoms.Stack.compositionRepresentableEtale pW _ hpW
              (whole_inclusion_isRepresentableEtale Y W a).1⟩
        r.sectionData.val (op ⟨S_X, hX_mem⟩) =
          ((CategoryTheory.toSheafify (etaleTopology a.source.X.toSchPseudofunctor)
            (structurePresheaf a.source.X.toSchPseudofunctor ⋙
              forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op S_X))
            (globalFunctionsMap (yoneda.map ψ) s_lam))
    (D : IntegralClosedSubstack a.source)
    (c : sectionOrderChartEtale Y W a D)
    [IsIntegral c.U]
    (triv₁ : sectionOrderChartTrivialization Y W a M t₁ ht₁ D c)
    (triv₂ : sectionOrderChartTrivialization Y W a M t₂ ht₂ D c)
    (hM : triv₁.Mchart = triv₂.Mchart)
    (hMiso : hM ▸ triv₁.hMchart = triv₂.hMchart)
    (ρ : substackFunctionField Y W →+* c.U.functionField)
    (pW : StackInGroupoids.Hom (schemeStack c.U) a.sourceWhole.W.toStack)
    (e : Spec c.U.functionField ⟶ (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1)
    (_hDom_e : IsDominant e)
    (hLift : Nonempty (Pseudofunctor.StrongTrans.Modification
      (pW.vcomp (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left) c.p))
    (hCoarse : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (c.U.fromSpecStalk (genericPoint c.U)))).vcomp
        (pW.vcomp (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.1.left))
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e ≫ (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.2.1))))
    (hρ_germ : ∀ s : Γ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1, ⊤),
      ρ (a.fieldIso.symm ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.germToFunctionField ⊤ s)) =
        (Scheme.ΓSpecIso c.U.functionField).hom (e.appTop s)) :
    letI : Nonempty triv₁.O := triv₁.hDense.nonempty.to_subtype
    letI : Nonempty triv₂.O := triv₂.hDense.nonempty.to_subtype
    ρ (a.fieldIso.symm lam) =
      ((Scheme.Modules.trivializationGeneratorRationalUnit triv₂.Mchart triv₂.e
          triv₂.hDense triv₂.e *
        (Scheme.Modules.trivializationGeneratorRationalUnit triv₁.Mchart triv₁.e
          triv₁.hDense (hM.symm ▸ triv₂.e))⁻¹ : c.U.functionFieldˣ) :
        c.U.functionField) := by
  classical
  let AS := selectedCoarseDenseAffineOpen a.source a.sourceWhole
  let _ : IsLocallyNoetherian c.U := c.hLocallyNoetherian
  let _ : SheafOfModules.isInvertible c.U triv₁.Mchart := triv₁.hInvertible
  let _ : SheafOfModules.isInvertible c.U triv₂.Mchart := triv₂.hInvertible
  let _ : Nonempty triv₁.O := triv₁.hDense.nonempty.to_subtype
  let _ : Nonempty triv₂.O := triv₂.hDense.nonempty.to_subtype
  let _ : Nonempty U_V.1 := U_V.2.2
  let _ : Nonempty i_V.opensRange :=
    Nonempty.map (fun x : U_V.1 =>
      (⟨i_V x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i_V.opensRange)) U_V.2.2
  let S_pf := a.source.X.toSchPseudofunctor
  let ι : StackInGroupoids.Hom a.sourceWhole.W.toStack a.source.X :=
    (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left
  have collapse : ∀ {x y : rationalSectionRepresentative a.source.X M},
      rationalSection.mk x = rationalSection.mk y → rationalSectionGermRelation a.source.X M x y := by
    intro x y h
    have heqv := rationalSection.mk_eq_mk.mp h
    clear h
    induction heqv with
    | rel _ _ hrel => exact hrel
    | refl z => exact ⟨z.1, Set.subset_inter subset_rfl subset_rfl, fun _ => rfl⟩
    | symm _ _ _ ih =>
      obtain ⟨B, hB, heq⟩ := ih
      exact ⟨B, hB.trans (Set.inter_comm _ _).subset, fun V => (heq V).symm⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      let _ : TopologicalSpace (dmFiniteTypeProperStacks.points a.source.X) :=
        dmFiniteTypeProperStacks.pointsTopology a.source.X
      obtain ⟨B₁, hB₁, heq₁⟩ := ih₁
      obtain ⟨B₂, hB₂, heq₂⟩ := ih₂
      refine ⟨⟨B₁.1 ∩ B₂.1, B₁.2.1.inter B₂.2.1, B₁.2.2.inter_of_isOpen_left B₂.2.2 B₁.2.1⟩,
        fun p hp => ⟨(hB₁ hp.1).1, (hB₂ hp.2).2⟩, fun V =>
          (heq₁ (op ⟨V.unop.1, fun T g t => (V.unop.2 T g t).1⟩)).trans
            (heq₂ (op ⟨V.unop.1, fun T g t => (V.unop.2 T g t).2⟩))⟩
  obtain ⟨B₁, hB₁_sub, hB₁_eq⟩ := collapse (triv₁.sRep_eq.trans hr₁.symm)
  obtain ⟨B₂, hB₂_sub, hB₂_eq⟩ := collapse (triv₂.sRep_eq.trans hr₂.symm)
  let invI : StackInGroupoids.Hom a.source.X a.sourceWhole.W.toStack :=
    a.sourceWhole.W.lift (Pseudofunctor.StrongTrans.id _) (fun T w => by
      rw [a.source_is_whole]; trivial)
  let g_pts : StackPoints a.source.X → StackPoints a.sourceWhole.W.toStack :=
    Quot.map (fun b => ⟨b.S, b.isSpecOfField, (invI.app ⟨op b.S⟩).toFunctor.obj b.x⟩) (by
      rintro x y ⟨L, hL, i, j, ⟨e⟩⟩
      refine ⟨L, hL, i, j, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (invI.naturality i.op.toLoc)).symm.app x.x ≪≫
        (invI.app ⟨op L⟩).toFunctor.mapIso e ≪≫
        (Cat.Hom.toNatIso (invI.naturality j.op.toLoc)).app y.x)
  let ι_pts : StackPoints a.sourceWhole.W.toStack → StackPoints a.source.X :=
    Quot.map (fun b => ⟨b.S, b.isSpecOfField, (ι.app ⟨op b.S⟩).toFunctor.obj b.x⟩) (by
      rintro x y ⟨L, hL, i, j, ⟨e⟩⟩
      refine ⟨L, hL, i, j, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (ι.naturality i.op.toLoc)).symm.app x.x ≪≫
        (ι.app ⟨op L⟩).toFunctor.mapIso e ≪≫
        (Cat.Hom.toNatIso (ι.naturality j.op.toLoc)).app y.x)
  have hgi : Function.LeftInverse g_pts ι_pts := by
    intro z
    induction z using Quot.ind with
    | _ b =>
      rcases b with ⟨S, hS, ⟨x0, hx0⟩⟩
      rfl
  have hig : Function.RightInverse g_pts ι_pts := by
    intro z
    induction z using Quot.ind with
    | _ _ => rfl
  have hg_cont : @Continuous _ _ (StackPoints.instTopologicalSpace a.source.X)
      (StackPoints.instTopologicalSpace a.sourceWhole.W.toStack) g_pts := by
    refine continuous_iSup_dom.2 fun T => continuous_iSup_dom.2 fun t => ?_
    rw [continuous_coinduced_dom]
    have hfun : g_pts ∘ StackPoints.ofScheme t =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp t invI) := by
      funext s
      refine Quot.sound ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (a.sourceWhole.W.toStack.toSchPseudofunctor.mapId
          (.mk (op (Spec (T.residueField s)))))).app _ ≪≫
        (Cat.Hom.toNatIso (invI.naturality (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
        (Cat.Hom.toNatIso (a.sourceWhole.W.toStack.toSchPseudofunctor.mapId
          (.mk (op (Spec (T.residueField s)))))).symm.app _
    rw [hfun]
    exact continuous_iSup_rng (i := T)
      (continuous_iSup_rng (i := Pseudofunctor.StrongTrans.vcomp t invI) continuous_coinduced_rng)
  have hι_cont : @Continuous _ _ (StackPoints.instTopologicalSpace a.sourceWhole.W.toStack)
      (StackPoints.instTopologicalSpace a.source.X) ι_pts := by
    refine continuous_iSup_dom.2 fun T => continuous_iSup_dom.2 fun t => ?_
    rw [continuous_coinduced_dom]
    have hfun : ι_pts ∘ StackPoints.ofScheme t =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp t ι) := by
      funext s
      refine Quot.sound ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (S_pf.mapId
          (.mk (op (Spec (T.residueField s)))))).app _ ≪≫
        (Cat.Hom.toNatIso (ι.naturality (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
        (Cat.Hom.toNatIso (S_pf.mapId
          (.mk (op (Spec (T.residueField s)))))).symm.app _
    rw [hfun]
    exact continuous_iSup_rng (i := T)
      (continuous_iSup_rng (i := Pseudofunctor.StrongTrans.vcomp t ι) continuous_coinduced_rng)
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points a.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology a.source.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack
  let hHomeo : dmFiniteTypeProperStacks.points a.source.X ≃ₜ
      dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack :=
    Homeomorph.mk ⟨g_pts, ι_pts, hig, hgi⟩ hg_cont hι_cont
  let B_X_set : Set (dmFiniteTypeProperStacks.points a.source.X) := g_pts ⁻¹' B_W.val
  have hB_X_open : IsOpen B_X_set := B_W.2.1.preimage hg_cont
  have hB_X_dense : Dense B_X_set :=
    dense_iff_inter_open.mpr fun U hUo hUne => by
      obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := B_W.2.2.inter_open_nonempty (g_pts '' U)
        (hHomeo.isOpenMap _ hUo) (hUne.image _)
      exact ⟨x, hx, hy⟩
  let A_all : Set (dmFiniteTypeProperStacks.points a.source.X) :=
    r.denseOpen.val ∩ B₁.val ∩ B₂.val ∩ B_X_set
  have hA_all_open : IsOpen A_all :=
    ((r.denseOpen.2.1.inter B₁.2.1).inter B₂.2.1).inter hB_X_open
  have hA_all_dense : Dense A_all :=
    (((r.denseOpen.2.2.inter_of_isOpen_left B₁.2.2 r.denseOpen.2.1).inter_of_isOpen_left
      B₂.2.2 (r.denseOpen.2.1.inter B₁.2.1)).inter_of_isOpen_left
      hB_X_dense ((r.denseOpen.2.1.inter B₁.2.1).inter B₂.2.1))
  have hcp_cont : Continuous (StackPoints.ofScheme c.p) := by
    rw [StackPoints.instTopologicalSpace]
    exact continuous_iSup_rng (i := c.U)
      (continuous_iSup_rng (i := c.p) continuous_coinduced_rng)
  have hcp_open : IsOpenMap (StackPoints.ofScheme c.p) :=
    HodgeAtoms.Stack.etaleChart_isOpenMap c.p c.hp
  let O_all : c.U.Opens := ⟨(StackPoints.ofScheme c.p) ⁻¹' A_all, hA_all_open.preimage hcp_cont⟩
  let O_comm : c.U.Opens := triv₁.O ⊓ triv₂.O ⊓ O_all
  have hO_comm_ne : (O_comm : Set c.U).Nonempty := by
    have hO12_ne : ((triv₁.O ⊓ triv₂.O : c.U.Opens) : Set c.U).Nonempty :=
      triv₂.hDense.inter_open_nonempty triv₁.O triv₁.O.isOpen triv₁.hDense.nonempty
    have hImgOpen : IsOpen (StackPoints.ofScheme c.p '' ((triv₁.O ⊓ triv₂.O : c.U.Opens) : Set c.U)) :=
      hcp_open _ (triv₁.O ⊓ triv₂.O).isOpen
    have hImgNe : (StackPoints.ofScheme c.p '' ((triv₁.O ⊓ triv₂.O : c.U.Opens) : Set c.U)).Nonempty :=
      hO12_ne.image _
    obtain ⟨_, ⟨x, hx12, rfl⟩, hxA⟩ := hA_all_dense.inter_open_nonempty _ hImgOpen hImgNe
    exact ⟨x, hx12, hxA⟩
  have : Nonempty O_comm := hO_comm_ne.to_subtype
  obtain ⟨μL⟩ := hLift
  let ι' : a.sourceWhole.W.toStack.toSchPseudofunctor ⟶ a.source.X.toSchPseudofunctor := ι
  let invI' : a.source.X.toSchPseudofunctor ⟶ a.sourceWhole.W.toStack.toSchPseudofunctor := invI
  let pW' : (schemeStack c.U).toSchPseudofunctor ⟶ a.sourceWhole.W.toStack.toSchPseudofunctor := pW
  let cp' : (schemeStack c.U).toSchPseudofunctor ⟶ a.source.X.toSchPseudofunctor := c.p
  have hLiftIso : pW' ≫ ι' ≅ cp' :=
    Pseudofunctor.StrongTrans.isoMk (η := pW' ≫ ι') (θ := cp')
      (fun T => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => @asIso _ _ _ _ ((μL.app T).toNatTrans.app x)
          ((a.source.X.isGroupoid T.as.unop).all_isIso _))
        (fun h => (μL.app T).toNatTrans.naturality h)))
      (fun u => μL.naturality u)
  have hinvI_ι : (invI' ≫ ι') = 𝟙 a.source.X.toSchPseudofunctor :=
    a.sourceWhole.W.lift_comp_inclusion (Pseudofunctor.StrongTrans.id _) (fun T w => by
      rw [a.source_is_whole]; trivial)
  have hpW_et : IsRepresentableWith (HoldsViaSome @Etale) pW := by
    have hcp_invI : IsRepresentableWith (HoldsViaSome @Etale) (cp' ≫ invI') :=
      HodgeAtoms.Stack.compositionRepresentableEtale c.p invI c.hp
        (whole_inclusion_isRepresentableEtale Y W a).2
    have ηX : (cp' ≫ invI') ≫ ι' ≅ pW' ≫ ι' :=
      (α_ cp' invI' ι') ≪≫ whiskerLeftIso cp' (eqToIso hinvI_ι) ≪≫ (ρ_ cp') ≪≫ hLiftIso.symm
    have ηW : cp' ≫ invI' ≅ pW' :=
      Pseudofunctor.StrongTrans.isoMk (η := cp' ≫ invI') (θ := pW')
        (fun T => Cat.Hom.isoMk (NatIso.ofComponents
          (fun x =>
            { hom := ObjectProperty.homMk ((ηX.hom.as.app T).toNatTrans.app x)
              inv := ObjectProperty.homMk ((ηX.inv.as.app T).toNatTrans.app x)
              hom_inv_id := ObjectProperty.hom_ext _ (by
                have h : (ηX.hom.as.app T ≫ ηX.inv.as.app T).toNatTrans.app x =
                    (Cat.Hom₂.toNatTrans (𝟙 (((cp' ≫ invI') ≫ ι').app T))).app x :=
                  congrFun (congrArg (fun m => (m.as.app T).toNatTrans.app) ηX.hom_inv_id) x
                rw [Cat.Hom.toNatTrans_comp, Cat.Hom.toNatTrans_id] at h
                exact h)
              inv_hom_id := ObjectProperty.hom_ext _ (by
                have h : (ηX.inv.as.app T ≫ ηX.hom.as.app T).toNatTrans.app x =
                    (Cat.Hom₂.toNatTrans (𝟙 ((pW' ≫ ι').app T))).app x :=
                  congrFun (congrArg (fun m => (m.as.app T).toNatTrans.app) ηX.inv_hom_id) x
                rw [Cat.Hom.toNatTrans_comp, Cat.Hom.toNatTrans_id] at h
                exact h) })
          (fun {x y} f => ObjectProperty.hom_ext _
            ((ηX.hom.as.app T).toNatTrans.naturality f))))
        (fun {T₁ T₂} f => by
          ext x
          apply ObjectProperty.hom_ext
          have hnat := congrFun (congrArg (fun m => m.toNatTrans.app) (ηX.hom.as.naturality f)) x
          have hι_nat := (Cat.Hom.toNatIso (ι'.naturality f)).hom.naturality
            (ObjectProperty.homMk ((ηX.hom.as.app T₁).toNatTrans.app x) :
              ((cp' ≫ invI').app T₁).toFunctor.obj x ⟶ (pW'.app T₁).toFunctor.obj x)
          have hv : ∀ (H : (schemeStack c.U).toSchPseudofunctor ⟶
                a.sourceWhole.W.toStack.toSchPseudofunctor),
              ((H ≫ ι').naturality f).hom.toNatTrans.app x =
                ((H.naturality f).hom.toNatTrans.app x).hom ≫
                  (Cat.Hom.toNatIso (ι'.naturality f)).hom.app ((H.app T₁).toFunctor.obj x) := by
            intro H
            have hv_nat : ((H ≫ ι').naturality f).hom =
                (α_ ((schemeStack c.U).toSchPseudofunctor.map f) (H.app T₂) (ι'.app T₂)).inv ≫
                ((H.naturality f).hom ▷ ι'.app T₂) ≫
                (α_ (H.app T₁) (a.sourceWhole.W.toStack.toSchPseudofunctor.map f) (ι'.app T₂)).hom ≫
                (H.app T₁ ◁ (ι'.naturality f).hom) ≫
                (α_ (H.app T₁) (ι'.app T₁) (a.source.X.toSchPseudofunctor.map f)).inv :=
              Oplax.StrongTrans.vcomp_naturality_hom H.toOplax ι'.toOplax f
            refine (congrArg (fun m => m.toNatTrans.app x) hv_nat).trans ?_
            simp only [Cat.Hom.toNatTrans_comp, Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans,
              NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
              Cat.associator_hom_app, Cat.associator_inv_app, eqToHom_refl,
              Category.id_comp, Category.comp_id]
            rfl
          have hL : (((schemeStack c.U).toSchPseudofunctor.map f ◁ ηX.hom.as.app T₂) ≫
              ((pW' ≫ ι').naturality f).hom).toNatTrans.app x =
              ((ηX.hom.as.app T₂).toNatTrans.app
                (((schemeStack c.U).toSchPseudofunctor.map f).toFunctor.obj x) ≫
              ((pW'.naturality f).hom.toNatTrans.app x).hom) ≫
              (Cat.Hom.toNatIso (ι'.naturality f)).hom.app ((pW'.app T₁).toFunctor.obj x) := by
            simp only [Cat.Hom.toNatTrans_comp, Cat.whiskerLeft_toNatTrans, NatTrans.comp_app,
              Functor.whiskerLeft_app]
            rw [hv pW']
            exact (Category.assoc _ _ _).symm
          have hR : ((((cp' ≫ invI') ≫ ι').naturality f).hom ≫
              (ηX.hom.as.app T₁ ▷ a.source.X.toSchPseudofunctor.map f)).toNatTrans.app x =
              ((((cp' ≫ invI').naturality f).hom.toNatTrans.app x).hom ≫
              ((a.sourceWhole.W.toStack.toSchPseudofunctor.map f).toFunctor.map
                (ObjectProperty.homMk ((ηX.hom.as.app T₁).toNatTrans.app x) :
                  ((cp' ≫ invI').app T₁).toFunctor.obj x ⟶ (pW'.app T₁).toFunctor.obj x)).hom) ≫
              (Cat.Hom.toNatIso (ι'.naturality f)).hom.app ((pW'.app T₁).toFunctor.obj x) := by
            simp only [Cat.Hom.toNatTrans_comp, Cat.whiskerRight_toNatTrans, NatTrans.comp_app,
              Functor.whiskerRight_app]
            rw [hv (cp' ≫ invI')]
            have hι_nat' : ((a.sourceWhole.W.toStack.toSchPseudofunctor.map f).toFunctor.map
                (ObjectProperty.homMk ((ηX.hom.as.app T₁).toNatTrans.app x) :
                  ((cp' ≫ invI').app T₁).toFunctor.obj x ⟶ (pW'.app T₁).toFunctor.obj x)).hom ≫
                (Cat.Hom.toNatIso (ι'.naturality f)).hom.app ((pW'.app T₁).toFunctor.obj x) =
                (Cat.Hom.toNatIso (ι'.naturality f)).hom.app (((cp' ≫ invI').app T₁).toFunctor.obj x) ≫
                (a.source.X.toSchPseudofunctor.map f).toFunctor.map
                  ((ηX.hom.as.app T₁).toNatTrans.app x) := hι_nat
            refine (Category.assoc _ _ _).trans ?_
            exact (congrArg
              (fun u => (((cp' ≫ invI').naturality f).hom.toNatTrans.app x).hom ≫ u)
              hι_nat'.symm).trans (Category.assoc _ _ _).symm
          have heq := hL.symm.trans (hnat.trans hR)
          exact (Iso.cancel_iso_hom_right _ _
            ((Cat.Hom.toNatIso (ι'.naturality f)).app ((pW'.app T₁).toFunctor.obj x))).mp heq)
    exact HodgeAtoms.Stack.isRepresentableWith_of_iso ηW hcp_invI
  let pWO : StackInGroupoids.Hom (schemeStack O_comm.toScheme) a.sourceWhole.W.toStack :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map O_comm.ι)).vcomp pW
  have hpWO : IsRepresentableWith (HoldsViaSome @Etale) pWO :=
    HodgeAtoms.Stack.compositionRepresentableEtale _ pW
      (HodgeAtoms.Stack.schemeMap_isRepresentableWith O_comm.ι inferInstance) hpW_et
  have hO_comm_B_W : ∀ (T' : Scheme.{u}) (g : AlgSpace.ofScheme.obj T' ⟶ AlgSpace.ofScheme.obj O_comm.toScheme) (t : T'),
      dmFiniteTypeProperStacks.pointOfScheme a.sourceWhole.W.toStack T'
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) pWO) t ∈ B_W.val := by
    intro T' g t
    let g' : T' ⟶ O_comm.toScheme := yoneda.preimage g.hom
    have hg' : yoneda.map g' = g.hom := yoneda.map_preimage _
    have hptW : dmFiniteTypeProperStacks.pointOfScheme a.sourceWhole.W.toStack T'
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) pWO) t =
        StackPoints.ofScheme pW (O_comm.ι (g' t)) := by
      change dmFiniteTypeProperStacks.pointOfScheme a.sourceWhole.W.toStack T'
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map O_comm.ι)) pW)) t = _
      rw [← hg']
      exact (StackPoints.ofScheme_precomp _ g' t).trans (StackPoints.ofScheme_precomp pW O_comm.ι (g' t))
    rw [hptW]
    have hι_pW : ι_pts (StackPoints.ofScheme pW (O_comm.ι (g' t))) =
        StackPoints.ofScheme c.p (O_comm.ι (g' t)) := by
      have h1 : ι_pts (StackPoints.ofScheme pW (O_comm.ι (g' t))) =
          StackPoints.ofScheme (pW.vcomp ι) (O_comm.ι (g' t)) := by
        refine Quot.sound ⟨Spec (c.U.residueField (O_comm.ι (g' t))),
          ⟨c.U.residueField (O_comm.ι (g' t)), Field.toIsField _, ⟨Iso.refl _⟩⟩,
          𝟙 _, 𝟙 _, ⟨?_⟩⟩
        exact (Cat.Hom.toNatIso (S_pf.mapId _)).app _ ≪≫
          (Cat.Hom.toNatIso (ι.naturality (c.U.fromSpecResidueField _).op.toLoc)).app _ ≪≫
          ((Cat.Hom.toNatIso (S_pf.mapId _)).app _).symm
      rw [h1]
      refine Quot.sound ⟨Spec (c.U.residueField (O_comm.ι (g' t))),
        ⟨c.U.residueField (O_comm.ι (g' t)), Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (S_pf.mapId _)).app _ ≪≫
        (S_pf.map (c.U.fromSpecResidueField _).op.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hLiftIso ⟨op c.U⟩)).app ⟨⟨𝟙 c.U⟩⟩) ≪≫
        ((Cat.Hom.toNatIso (S_pf.mapId _)).app _).symm
    have hmemX : StackPoints.ofScheme c.p (O_comm.ι (g' t)) ∈ B_X_set := (g' t).2.2.2
    rw [← hι_pW] at hmemX
    change g_pts (ι_pts (StackPoints.ofScheme pW (O_comm.ι (g' t)))) ∈ B_W.val at hmemX
    rw [hgi] at hmemX
    exact hmemX
  obtain ⟨ψ, hX_mem, hψ_fac, hr_val⟩ := hB_W_sub O_comm.toScheme pWO hpWO hO_comm_B_W
  have hrange_gen : Set.range (c.U.fromSpecStalk (genericPoint c.U)) ⊆ Set.range O_comm.ι := by
    rintro _ ⟨ξ, rfl⟩
    have hξ : c.U.fromSpecStalk (genericPoint c.U) ξ = genericPoint c.U :=
      eq_genericPoint_of_mem_range_fromSpecStalk ⟨ξ, rfl⟩
    rw [hξ]
    exact ⟨⟨genericPoint c.U, Scheme.genericPoint_mem O_comm⟩, rfl⟩
  let η_O : Spec c.U.functionField ⟶ O_comm.toScheme :=
    IsOpenImmersion.lift O_comm.ι (c.U.fromSpecStalk (genericPoint c.U)) hrange_gen
  have hη_O_fac : η_O ≫ O_comm.ι = c.U.fromSpecStalk (genericPoint c.U) :=
    IsOpenImmersion.lift_fac _ _ _
  have : Mono AS.2.2.2.1 := by
    apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ AS.2.2.2.2.2.2.2.2.2.1
    intro _ _ g _; exact inferInstance
  have hcomp_e : η_O ≫ ψ ≫ i_V = e := by
    apply yoneda.map_injective
    apply (cancel_mono AS.2.2.2.1).mp
    obtain ⟨μC⟩ := hCoarse
    let M_c := AS.1.left
    let π_c := AS.2.1.left
    let j_c := AS.2.2.2.1
    calc yoneda.map (η_O ≫ ψ ≫ i_V) ≫ j_c
        = yoneda.map η_O ≫ (yoneda.map (ψ ≫ i_V) ≫ j_c) := by simp [Functor.map_comp, Category.assoc]
      _ = yoneda.map η_O ≫ homOfStrongTrans (pWO.vcomp π_c) := by rw [hψ_fac]
      _ = yoneda.map e ≫ j_c := by
          ext T g
          have hC := hom_eq M_c.obj ((μC.app ⟨T⟩).toNatTrans.app ⟨⟨g⟩⟩)
          change pt M_c.obj ((π_c.app ⟨T⟩).toFunctor.obj
              ((pW.app ⟨T⟩).toFunctor.obj ⟨⟨(g ≫ η_O) ≫ O_comm.ι⟩⟩)) = j_c.app T (g ≫ e)
          rw [Category.assoc, hη_O_fac]
          exact hC
  let s_top : Γ(U_V.1, ⊤) := representedGlobalSectionsEvaluation U_V.1 s_lam
  let q_top : Γ(O_comm.toScheme, ⊤) := ψ.appTop s_top
  let q_comm : Γ(c.U, O_comm) := (c.U.restrictFunctorΓ.hom.app (op O_comm)) q_top
  have hgerm_q : c.U.germToFunctionField O_comm q_comm =
      (Scheme.ΓSpecIso c.U.functionField).hom (η_O.appTop q_top) := by
    have happ := Scheme.fromSpecStalk_app (X := c.U) (x := genericPoint c.U) (U := O_comm)
      (Scheme.genericPoint_mem O_comm)
    have hle1 : ⊤ ≤ (c.U.fromSpecStalk (genericPoint c.U)) ⁻¹ᵁ O_comm := by
      intro ξ _
      have hξ : c.U.fromSpecStalk (genericPoint c.U) ξ = genericPoint c.U :=
        eq_genericPoint_of_mem_range_fromSpecStalk ⟨ξ, rfl⟩
      change c.U.fromSpecStalk (genericPoint c.U) ξ ∈ O_comm
      rw [hξ]
      exact Scheme.genericPoint_mem O_comm
    have happLE : (c.U.fromSpecStalk (genericPoint c.U)).appLE O_comm ⊤ hle1 q_comm =
        (Scheme.ΓSpecIso c.U.functionField).inv (c.U.germToFunctionField O_comm q_comm) := by
      rw [Scheme.Hom.appLE, happ]
      change (Spec c.U.functionField).presheaf.map _
          ((Spec c.U.functionField).presheaf.map _
            ((Scheme.ΓSpecIso c.U.functionField).inv (c.U.germToFunctionField O_comm q_comm))) = _
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
      have h_id : (homOfLE (show ⊤ ≤ (c.U.fromSpecStalk (genericPoint c.U)) ⁻¹ᵁ O_comm from hle1) ≫
          homOfLE le_top : (⊤ : (Spec c.U.functionField).Opens) ⟶ ⊤) = 𝟙 ⊤ := Subsingleton.elim _ _
      rw [h_id, op_id, CategoryTheory.Functor.map_id]
      rfl
    have happLE2 : (c.U.fromSpecStalk (genericPoint c.U)).appLE O_comm ⊤ hle1 q_comm =
        η_O.appTop q_top := by
      have hfac := Scheme.Hom.appLE_comp_appLE η_O O_comm.ι O_comm ⊤ ⊤ (by intro x _; exact x.2) le_rfl
      have hle_eq : ∀ (f : Spec c.U.functionField ⟶ c.U)
          (_ : f = c.U.fromSpecStalk (genericPoint c.U)) (hf : ⊤ ≤ f ⁻¹ᵁ O_comm),
          f.appLE O_comm ⊤ hf q_comm =
            (c.U.fromSpecStalk (genericPoint c.U)).appLE O_comm ⊤ hle1 q_comm := by
        rintro _ rfl _; rfl
      rw [← hle_eq (η_O ≫ O_comm.ι) hη_O_fac (by rw [hη_O_fac]; exact hle1),
        ← ConcreteCategory.congr_hom hfac q_comm]
      change η_O.appLE ⊤ ⊤ le_rfl (O_comm.ι.appLE O_comm ⊤ (by intro x _; exact x.2) q_comm) = _
      have h1_gen : ∀ {X : Scheme.{u}} (O : X.Opens) (q : Γ(O.toScheme, ⊤)),
          O.ι.appLE O ⊤ (by intro x _; exact x.2) ((X.restrictFunctorΓ.hom.app (op O)) q) = q := by
        intro X O q
        have hcomp : X.restrictFunctorΓ.hom.app (op O) ≫
            O.ι.appLE O ⊤ (by intro x _; exact x.2) = 𝟙 _ := by
          have hof : O.ι.appLE O ⊤ (by intro x _; exact x.2) =
              X.presheaf.map (homOfLE (by
                show O.ι ''ᵁ ⊤ ≤ O
                intro x hx; rcases hx with ⟨y, -, rfl⟩; exact y.2)).op :=
            Scheme.ofRestrict_appLE X O.isOpenEmbedding O ⊤ (by intro x _; exact x.2)
          refine (congrArg₂ (· ≫ ·) (Scheme.restrictFunctorΓ_hom_app (op O)) hof).trans ?_
          exact (X.presheaf.map_comp _ _).symm.trans
            ((congrArg X.presheaf.map
              (Subsingleton.elim _ (𝟙 (op (O.isOpenEmbedding.functor.obj ⊤))))).trans
              (X.presheaf.map_id _))
        exact ConcreteCategory.congr_hom hcomp q
      have htop_gen : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤),
          f.appLE ⊤ ⊤ e = f.appTop := by
        intro X Y f e
        dsimp only [Scheme.Hom.appLE]
        exact (congrArg (f.app ⊤ ≫ ·)
          ((congrArg X.presheaf.map (Subsingleton.elim _ (𝟙 (op (⊤ : X.Opens))))).trans
            (X.presheaf.map_id (op ⊤)))).trans (Category.comp_id _)
      rw [h1_gen O_comm q_top]
      exact ConcreteCategory.congr_hom (htop_gen η_O le_rfl) q_top
    rw [← happLE2, happLE]
    exact (Iso.inv_hom_id_apply (Scheme.ΓSpecIso c.U.functionField) _).symm
  have hρ_lam : ρ (a.fieldIso.symm lam) = c.U.germToFunctionField O_comm q_comm := by
    have : IsAffine AS.2.2.1 := (selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole).1
    have : IsFractionRing Γ(AS.2.2.1, ⊤) AS.2.2.1.functionField :=
      functionField_isFractionRing_of_isAffineOpen AS.2.2.1 ⊤ (isAffineOpen_top AS.2.2.1)
    obtain ⟨a₀, b₀, hb₀, hlam_div⟩ := IsFractionRing.div_surjective Γ(AS.2.2.1, ⊤) lam
    have hb₀_ne : b₀ ≠ 0 := nonZeroDivisors.ne_zero hb₀
    let g_V : Γ(AS.2.2.1, i_V.opensRange) := (IsOpenImmersion.ΓIsoTop i_V).hom s_top
    have hmul_V : g_V * AS.2.2.1.presheaf.map (homOfLE le_top).op b₀ =
        AS.2.2.1.presheaf.map (homOfLE le_top).op a₀ := by
      apply AS.2.2.1.germToFunctionField_injective i_V.opensRange
      rw [map_mul,
        AS.2.2.1.presheaf.germ_res_apply (homOfLE le_top) (genericPoint AS.2.2.1)
          (Scheme.genericPoint_mem i_V.opensRange) b₀,
        AS.2.2.1.presheaf.germ_res_apply (homOfLE le_top) (genericPoint AS.2.2.1)
          (Scheme.genericPoint_mem i_V.opensRange) a₀]
      have hlam_g : AS.2.2.1.germToFunctionField i_V.opensRange g_V = lam := hlam_eq.symm
      rw [hlam_g, ← hlam_div]
      have hb₀_ff_ne : algebraMap Γ(AS.2.2.1, ⊤) AS.2.2.1.functionField b₀ ≠ 0 :=
        fun h0 => hb₀_ne (AS.2.2.1.germToFunctionField_injective ⊤ (h0.trans (map_zero _).symm))
      exact div_mul_cancel₀ _ hb₀_ff_ne
    have hmul_U : s_top * i_V.appTop b₀ = i_V.appTop a₀ := by
      have hinv := congrArg (IsOpenImmersion.ΓIsoTop i_V).inv hmul_V
      rw [map_mul] at hinv
      have h1 : (IsOpenImmersion.ΓIsoTop i_V).inv g_V = s_top :=
        Iso.hom_inv_id_apply (IsOpenImmersion.ΓIsoTop i_V) s_top
      have h2_gen : ∀ {V U : Scheme.{u}} (i : U ⟶ V) [IsOpenImmersion i] (r : Γ(V, ⊤)),
          (IsOpenImmersion.ΓIsoTop i).inv (V.presheaf.map (homOfLE le_top).op r) = i.appTop r := by
        intro V U i _ r
        have hcomp : V.presheaf.map (homOfLE le_top).op ≫ (IsOpenImmersion.ΓIsoTop i).inv =
            i.appTop := by
          dsimp only [IsOpenImmersion.ΓIsoTop, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv]
          rw [Scheme.Hom.appIso_hom']
          dsimp only [Scheme.Hom.appLE]
          rw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
            show ((homOfLE le_top).op ≫ (eqToIso i.image_top_eq_opensRange.symm).op.inv :
              op (⊤ : V.Opens) ⟶ op (i ''ᵁ ⊤)) = (homOfLE le_top).op from Subsingleton.elim _ _,
            Category.assoc, i.naturality_assoc, ← CategoryTheory.Functor.map_comp]
          exact (congrArg (i.app ⊤ ≫ ·)
            ((congrArg U.presheaf.map (Subsingleton.elim _ (𝟙 (op (⊤ : U.Opens))))).trans
              (U.presheaf.map_id (op ⊤)))).trans (Category.comp_id _)
        exact ConcreteCategory.congr_hom hcomp r
      rw [h1, h2_gen i_V b₀, h2_gen i_V a₀] at hinv
      exact hinv
    have hmul_spec : (Scheme.ΓSpecIso c.U.functionField).hom (η_O.appTop q_top) *
        (Scheme.ΓSpecIso c.U.functionField).hom (e.appTop b₀) =
        (Scheme.ΓSpecIso c.U.functionField).hom (e.appTop a₀) := by
      have h1 := congrArg (fun x => (Scheme.ΓSpecIso c.U.functionField).hom (η_O.appTop (ψ.appTop x))) hmul_U
      rw [map_mul, map_mul, map_mul] at h1
      have hcomp_app : ∀ r : Γ(AS.2.2.1, ⊤), η_O.appTop (ψ.appTop (i_V.appTop r)) = e.appTop r := by
        intro r
        rw [← hcomp_e, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
        rfl
      rw [hcomp_app b₀, hcomp_app a₀] at h1
      exact h1
    rw [← hgerm_q, ← hρ_germ b₀, ← hρ_germ a₀] at hmul_spec
    have hb₀_ff_ne : AS.2.2.1.germToFunctionField ⊤ b₀ ≠ 0 :=
      fun h0 => hb₀_ne (AS.2.2.1.germToFunctionField_injective ⊤ (h0.trans (map_zero _).symm))
    have hb₀_ρ_ne : ρ (a.fieldIso.symm (AS.2.2.1.germToFunctionField ⊤ b₀)) ≠ 0 :=
      ((isUnit_iff_ne_zero.mpr hb₀_ff_ne).map (ρ.comp a.fieldIso.symm.toRingHom)).ne_zero
    have hdiv_ρ : ρ (a.fieldIso.symm lam) *
        ρ (a.fieldIso.symm (AS.2.2.1.germToFunctionField ⊤ b₀)) =
        ρ (a.fieldIso.symm (AS.2.2.1.germToFunctionField ⊤ a₀)) := by
      have h1 : a.fieldIso.symm lam * a.fieldIso.symm (AS.2.2.1.germToFunctionField ⊤ b₀) =
          a.fieldIso.symm (AS.2.2.1.germToFunctionField ⊤ a₀) := by
        refine (map_mul a.fieldIso.symm _ _).symm.trans ?_
        congr 1
        rw [← hlam_div]
        exact div_mul_cancel₀ _ hb₀_ff_ne
      exact (map_mul ρ _ _).symm.trans (congrArg ρ h1)
    exact mul_right_cancel₀ hb₀_ρ_ne (hdiv_ρ.trans hmul_spec.symm)
  let O_comm_et : AlgebraicSpaceEtaleObject S_pf :=
    zariskiRestrictionObj S_pf c.U c.p c.hp O_comm
  let S_X : AlgebraicSpaceEtaleObject S_pf :=
    ⟨AlgSpace.ofScheme.obj O_comm.toScheme, pWO.vcomp ι,
      HodgeAtoms.Stack.compositionRepresentableEtale pWO ι hpWO
        (whole_inclusion_isRepresentableEtale Y W a).1⟩
  let k_iso : S_X ⟶ O_comm_et :=
    ⟨𝟙 (AlgSpace.ofScheme.obj O_comm.toScheme),
      (α_ (HodgeAtoms.Stack.ofPresheafHom (yoneda.map O_comm.ι)) pW' ι') ≪≫
        whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom (yoneda.map O_comm.ι)) hLiftIso ≪≫
        (𝟙 O_comm_et : O_comm_et ⟶ O_comm_et).iso⟩
  have hk_mem : ∀ (T' : Scheme.{u}) (g : AlgSpace.ofScheme.obj T' ⟶ O_comm_et.V) (t : T'),
      dmFiniteTypeProperStacks.pointOfScheme a.source.X T'
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) O_comm_et.v) t ∈ A_all := by
    intro T' g t
    let g' : T' ⟶ O_comm.toScheme := yoneda.preimage g.hom
    have hg' : yoneda.map g' = g.hom := yoneda.map_preimage _
    have hpt : dmFiniteTypeProperStacks.pointOfScheme a.source.X T'
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) O_comm_et.v) t =
        StackPoints.ofScheme c.p (O_comm.ι (g' t)) := by
      have h1 : Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) O_comm_et.v =
          Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g'))
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map O_comm.ι)) c.p) := by
        rw [hg']; rfl
      exact (congrArg (fun f => dmFiniteTypeProperStacks.pointOfScheme a.source.X T' f t) h1).trans
        ((StackPoints.ofScheme_precomp _ g' t).trans (StackPoints.ofScheme_precomp c.p O_comm.ι (g' t)))
    rw [hpt]
    exact (g' t).2.2
  let chartRingHomO : Γ(c.U, O_comm) →+* (structureSheaf S_pf).obj.obj (op O_comm_et) :=
    ((CategoryTheory.toSheafify (etaleTopology S_pf)
        (structurePresheaf S_pf ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app
        (op O_comm_et)).hom.comp
      ((HodgeAtoms.Stack.representedGlobalSectionsEvaluation O_comm.toScheme).symm.toRingHom.comp
        (c.U.restrictFunctorΓ.inv.app (op O_comm)).hom)
  have hr_O_comm : (r.sectionData.val (op ⟨O_comm_et, fun T' g t => (hk_mem T' g t).1.1.1⟩) :
      (structureSheaf S_pf).obj.obj (op O_comm_et)) =
      chartRingHomO q_comm := by
    have hnat_r := r.sectionData.property (show (⟨S_X, hX_mem⟩ :
      denseOpenEtaleSubcategory a.source.X r.denseOpen) ⟶
      ⟨O_comm_et, fun T' g t => (hk_mem T' g t).1.1.1⟩ from ObjectProperty.homMk k_iso).op
    change (structureSheaf S_pf).obj.map k_iso.op
        (r.sectionData.val (op ⟨O_comm_et, fun T' g t => (hk_mem T' g t).1.1.1⟩) :
          (structureSheaf S_pf).obj.obj (op O_comm_et)) =
      r.sectionData.val (op ⟨S_X, hX_mem⟩) at hnat_r
    let η := CategoryTheory.toSheafify (etaleTopology S_pf)
      (structurePresheaf S_pf ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1})
    let ir := CategoryTheory.isoSheafify (etaleTopology S_pf)
      (HodgeAtoms.Stack.structurePresheaf_isSheaf a.source.X)
    have hnat_η := ConcreteCategory.congr_hom (η.naturality k_iso.op)
      ((HodgeAtoms.Stack.representedGlobalSectionsEvaluation O_comm.toScheme).symm
        ((c.U.restrictFunctorΓ.inv.app (op O_comm)).hom q_comm))
    have hq_cancel : (c.U.restrictFunctorΓ.inv.app (op O_comm)).hom q_comm = q_top :=
      Iso.hom_inv_id_apply (c.U.restrictFunctorΓ.app (op O_comm)) q_top
    have hglob_eq : (HodgeAtoms.Stack.representedGlobalSectionsEvaluation O_comm.toScheme).symm q_top =
        globalFunctionsMap (yoneda.map ψ) s_lam := by
      apply (HodgeAtoms.Stack.representedGlobalSectionsEvaluation O_comm.toScheme).injective
      rw [RingEquiv.apply_symm_apply]
      change q_top = (globalFunctionsMap (yoneda.map ψ) s_lam).1
        (Functor.elementsMk (yoneda.obj O_comm.toScheme) (op O_comm.toScheme) (𝟙 O_comm.toScheme))
      erw [globalFunctionsMap_apply_val]
      exact s_lam.2 (j := Functor.elementsMk (yoneda.obj U_V.1) (op U_V.1) (𝟙 U_V.1))
        (j' := (CategoryTheory.NatTrans.mapElements (yoneda.map ψ)).obj
          (Functor.elementsMk (yoneda.obj O_comm.toScheme) (op O_comm.toScheme) (𝟙 O_comm.toScheme)))
        { hom := ψ.op
          map_val := by
            change ψ ≫ 𝟙 U_V.1 = 𝟙 O_comm.toScheme ≫ ψ
            rw [Category.comp_id, Category.id_comp] }
    have hmap_chart : (structureSheaf S_pf).obj.map k_iso.op (chartRingHomO q_comm) =
        r.sectionData.val (op ⟨S_X, hX_mem⟩) := by
      refine hnat_η.symm.trans ?_
      change η.app (op S_X) (globalFunctionsMap (𝟙 (yoneda.obj O_comm.toScheme))
        ((HodgeAtoms.Stack.representedGlobalSectionsEvaluation O_comm.toScheme).symm
          ((c.U.restrictFunctorΓ.inv.app (op O_comm)).hom q_comm))) = _
      rw [hq_cancel, hglob_eq, hr_val, globalFunctionsMap_comp_apply, Category.id_comp]
    have hmap_inj : Function.Injective ((structureSheaf S_pf).obj.map k_iso.op) := by
      intro x₁ x₂ hx
      apply ((ir.app (op O_comm_et)).symm.ringCatIsoToRingEquiv).injective
      have hnat_inv := ir.inv.naturality k_iso.op
      have hid : ∀ z : globalFunctions (yoneda.obj O_comm.toScheme),
          (structurePresheaf S_pf).map k_iso.op z = z := fun z => by
        apply Subtype.ext; funext j
        erw [globalFunctionsMap_apply_val]
        let m : j.1.unop ⟶ O_comm.toScheme := j.2
        have hz := z.2 (j := j)
          (j' := Functor.elementsMk (yoneda.obj O_comm.toScheme) j.1 (m ≫ 𝟙 O_comm.toScheme))
          { hom := 𝟙 j.1
            map_val := by
              change 𝟙 j.1.unop ≫ m = m ≫ 𝟙 O_comm.toScheme
              rw [Category.id_comp, Category.comp_id] }
        have hmap_id : ((Functor.Elements.π (yoneda.obj O_comm.toScheme) ⋙ Scheme.Γ).map
            ({ hom := 𝟙 j.1, map_val := by
                change 𝟙 j.1.unop ≫ m = m ≫ 𝟙 O_comm.toScheme
                rw [Category.id_comp, Category.comp_id] } :
              j ⟶ Functor.elementsMk (yoneda.obj O_comm.toScheme) j.1 (m ≫ 𝟙 O_comm.toScheme)))
            (z.1 j) = z.1 j := by
          change Scheme.Γ.map (𝟙 j.1) (z.1 j) = z.1 j
          rw [CategoryTheory.Functor.map_id]; rfl
        exact hz.symm.trans hmap_id
      have h1' : ir.inv.app (op S_X) ((structureSheaf S_pf).obj.map k_iso.op x₁) =
          ir.inv.app (op O_comm_et) x₁ := (ConcreteCategory.congr_hom hnat_inv x₁).trans (hid _)
      have h2' : ir.inv.app (op S_X) ((structureSheaf S_pf).obj.map k_iso.op x₂) =
          ir.inv.app (op O_comm_et) x₂ := (ConcreteCategory.congr_hom hnat_inv x₂).trans (hid _)
      exact h1'.symm.trans ((congrArg (ir.inv.app (op S_X)) hx).trans h2')
    exact hmap_inj (hnat_r.trans hmap_chart.symm)
  cases triv₂ with
  | mk Mchart₂ hMchart₂ hInv₂ O₂ e₂ hDense₂ sRep₂ sRep₂_eq hChartMem₂ hGen₂ =>
  dsimp only at hM hMiso ⊢
  subst hM
  dsimp only at hMiso ⊢
  subst hMiso
  let Mchart := triv₁.Mchart
  let hMchart := triv₁.hMchart
  let i₁ : O_comm ⟶ triv₁.O := homOfLE (le_trans inf_le_left inf_le_left)
  let i₂ : O_comm ⟶ O₂ := homOfLE (le_trans inf_le_left inf_le_right)
  have hgen₁_O : (hMchart.hom.app (op O_comm)
      (ULift.up (Mchart.val.map i₁.op (Scheme.Modules.trivializationGenerator Mchart triv₁.e))) :
      M.val.obj (op O_comm_et)) =
      (r₁.sectionData.val (op ⟨O_comm_et, fun T' g t => (hr_sub (hk_mem T' g t).1.1.1).1⟩) : M.val.obj (op O_comm_et)) := by
    have hnatM := ConcreteCategory.congr_hom (hMchart.hom.naturality i₁.op)
      (ULift.up (Scheme.Modules.trivializationGenerator Mchart triv₁.e))
    change (hMchart.hom.app (op O_comm)
        (ULift.up (Mchart.val.map i₁.op (Scheme.Modules.trivializationGenerator Mchart triv₁.e))) :
        M.val.obj (op O_comm_et)) =
      M.val.map (zariskiRestrictionMap S_pf c.U c.p c.hp i₁).op
        (hMchart.hom.app (op triv₁.O) (ULift.up (Scheme.Modules.trivializationGenerator Mchart triv₁.e))) at hnatM
    rw [hnatM, triv₁.hGenerator]
    have hnat_s := triv₁.sRep.sectionData.property
      (show (⟨O_comm_et, fun T' g t => (hB₁_sub (hk_mem T' g t).1.1.2).1⟩ :
        denseOpenEtaleSubcategory a.source.X triv₁.sRep.denseOpen) ⟶
        ⟨zariskiRestrictionObj S_pf c.U c.p c.hp triv₁.O, triv₁.hChartMem⟩ from
        ObjectProperty.homMk (zariskiRestrictionMap S_pf c.U c.p c.hp i₁)).op
    change M.val.map (zariskiRestrictionMap S_pf c.U c.p c.hp i₁).op _ = _ at hnat_s
    rw [hnat_s]
    exact hB₁_eq (op ⟨O_comm_et, fun T' g t => (hk_mem T' g t).1.1.2⟩)
  have hgen₂_O : (hMchart.hom.app (op O_comm)
      (ULift.up (Mchart.val.map i₂.op (Scheme.Modules.trivializationGenerator Mchart e₂))) :
      M.val.obj (op O_comm_et)) =
      (r₂.sectionData.val (op ⟨O_comm_et, fun T' g t => (hr_sub (hk_mem T' g t).1.1.1).2⟩) : M.val.obj (op O_comm_et)) := by
    have hnatM := ConcreteCategory.congr_hom (hMchart.hom.naturality i₂.op)
      (ULift.up (Scheme.Modules.trivializationGenerator Mchart e₂))
    change (hMchart.hom.app (op O_comm)
        (ULift.up (Mchart.val.map i₂.op (Scheme.Modules.trivializationGenerator Mchart e₂))) :
        M.val.obj (op O_comm_et)) =
      M.val.map (zariskiRestrictionMap S_pf c.U c.p c.hp i₂).op
        (hMchart.hom.app (op O₂) (ULift.up (Scheme.Modules.trivializationGenerator Mchart e₂))) at hnatM
    rw [hnatM, hGen₂]
    have hnat_s := sRep₂.sectionData.property
      (show (⟨O_comm_et, fun T' g t => (hB₂_sub (hk_mem T' g t).1.2).1⟩ :
        denseOpenEtaleSubcategory a.source.X sRep₂.denseOpen) ⟶
        ⟨zariskiRestrictionObj S_pf c.U c.p c.hp O₂, hChartMem₂⟩ from
        ObjectProperty.homMk (zariskiRestrictionMap S_pf c.U c.p c.hp i₂)).op
    change M.val.map (zariskiRestrictionMap S_pf c.U c.p c.hp i₂).op _ = _ at hnat_s
    rw [hnat_s]
    exact hB₂_eq (op ⟨O_comm_et, fun T' g t => (hk_mem T' g t).1.2⟩)
  have hgen_smul : Mchart.val.map i₁.op (Scheme.Modules.trivializationGenerator Mchart triv₁.e) =
      q_comm • Mchart.val.map i₂.op (Scheme.Modules.trivializationGenerator Mchart e₂) := by
    apply ULift.up_injective
    have hinj : Function.Injective (hMchart.hom.app (op O_comm)) := by
      intro x y h
      have h1 := congr($(hMchart.hom_inv_id).app (op O_comm) x)
      have h2 := congr($(hMchart.hom_inv_id).app (op O_comm) y)
      exact h1.symm.trans ((congrArg (hMchart.inv.app (op O_comm)) h).trans h2)
    apply hinj
    let y₂ : M.val.obj (op O_comm_et) :=
      hMchart.hom.app (op O_comm)
        (ULift.up (Mchart.val.map i₂.op (Scheme.Modules.trivializationGenerator Mchart e₂)))
    have hsm : (hMchart.hom.app (op O_comm)
        (ULift.up (q_comm • Mchart.val.map i₂.op (Scheme.Modules.trivializationGenerator Mchart e₂))) :
        M.val.obj (op O_comm_et)) =
        chartRingHomO q_comm • y₂ :=
      (hMchart.hom.app (op O_comm)).hom.map_smul q_comm _
    change (hMchart.hom.app (op O_comm)
        (ULift.up (Mchart.val.map i₁.op (Scheme.Modules.trivializationGenerator Mchart triv₁.e))) :
        M.val.obj (op O_comm_et)) = _
    have hy₂ : y₂ = (r₂.sectionData.val (op ⟨O_comm_et, fun T' g t => (hr_sub (hk_mem T' g t).1.1.1).2⟩) :
        M.val.obj (op O_comm_et)) := hgen₂_O
    exact hgen₁_O.trans
      ((hr_eq O_comm_et (fun T' g t => (hk_mem T' g t).1.1.1)
        (fun T' g t => (hr_sub (hk_mem T' g t).1.1.1).1)
        (fun T' g t => (hr_sub (hk_mem T' g t).1.1.1).2)).trans
        ((congrArg₂
          (fun (a : (structureSheaf S_pf).obj.obj (op O_comm_et)) (b : M.val.obj (op O_comm_et)) => a • b)
          hr_O_comm hy₂.symm).trans hsm.symm))
  have hrat := congrArg (Scheme.Modules.rationalFunction Mchart triv₁.e triv₁.hDense O_comm) hgen_smul
  change (Scheme.Modules.rationalFunction Mchart triv₁.e triv₁.hDense O_comm)
      ((Scheme.Modules.presheaf Mchart).map i₁.op (Scheme.Modules.trivializationGenerator Mchart triv₁.e)) =
    (Scheme.Modules.rationalFunction Mchart triv₁.e triv₁.hDense O_comm)
      (q_comm • (Scheme.Modules.presheaf Mchart).map i₂.op (Scheme.Modules.trivializationGenerator Mchart e₂)) at hrat
  rw [Scheme.Modules.rationalFunction_map, Scheme.Modules.rationalFunction_smul,
    Scheme.Modules.rationalFunction_map,
    ← Scheme.Modules.coe_trivializationGeneratorRationalUnit,
    ← Scheme.Modules.coe_trivializationGeneratorRationalUnit,
    HodgeAtoms.Chow.trivializationGeneratorRationalUnit_self Mchart triv₁.e triv₁.hDense,
    Units.val_one] at hrat
  have hself₂ := HodgeAtoms.Chow.trivializationGeneratorRationalUnit_self Mchart e₂ hDense₂
  rw [hρ_lam, hself₂, one_mul, Units.val_inv_eq_inv_val]
  exact eq_inv_of_mul_eq_one_left hrat.symm


end HodgeAtoms.Stack
