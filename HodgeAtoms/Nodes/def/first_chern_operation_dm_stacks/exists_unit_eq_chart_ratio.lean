module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_etale_chart_public.sectionOrderChartEtale
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization_public.sectionOrderChartTrivialization
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.exists_unit_eq_chart_ratio.whole_inclusion_isRepresentableEtale
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.exists_unit_eq_chart_ratio.exists_unit_ratio_rep
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.exists_unit_eq_chart_ratio.chart_eval_eq_trivialization_ratio
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_exists_germ_repr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf

public section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For given representatives of the two sections choose a ratio, together
with a regular representative on a dense coarse open, agreement after pullback
on a dense open of the normalization and the chart evaluation formula. -/
theorem exists_unit_eq_chartRatioData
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
    (hr₂ : rationalSection.mk r₂ = t₂) :
    letI : IsIntegral (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole).2.2
        ∃ (r : rationalSectionRepresentative a.source.X
          (SheafOfModules.unit (structureSheaf a.source.X.toSchPseudofunctor))),
          r.denseOpen.val ⊆ r₁.denseOpen.val ∩ r₂.denseOpen.val ∧
          rationalSection.mk r ≠ zeroRationalSection a.source.X
            (SheafOfModules.unit (structureSheaf a.source.X.toSchPseudofunctor)) ∧
          (∀ (S : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor)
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
              (show M.val.obj (op S) from r₂.sectionData.val (op ⟨S, hS₂⟩))) ∧
          (∀ (Z : denseOpenEtaleSubcategory a.source.X r.denseOpen)
              (hZ₂ : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ Z.1.V) (t : T),
                dmFiniteTypeProperStacks.pointOfScheme a.source.X T
                  (Pseudofunctor.StrongTrans.vcomp
                    (HodgeAtoms.Stack.ofPresheafHom g.hom) Z.1.v) t ∈ r₂.denseOpen.val),
            Function.Injective (fun x : (structureSheaf a.source.X.toSchPseudofunctor).obj.obj (op Z.1) =>
              x • (show M.val.obj (op Z.1) from r₂.sectionData.val (op ⟨Z.1, hZ₂⟩)))) ∧
          ∃ (U_V : { U : Scheme.{u} // IsAffine U ∧ Nonempty U }),
            ∃ (i_V : U_V.1 ⟶ (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1),
              ∃ (hi_V : IsOpenImmersion i_V),
                ∃ (s_lam : globalFunctions (yoneda.obj U_V.1)),
                  ∃ (lam : (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.functionField),
                    ∃ (hlam_ne : lam ≠ 0),
                      ∃ (hlam_eq : letI : IsOpenImmersion i_V := hi_V
                    letI : Nonempty U_V.1 := U_V.2.2
                    letI : Nonempty i_V.opensRange :=
                      Nonempty.map (fun x : U_V.1 =>
                        (⟨i_V x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i_V.opensRange)) U_V.2.2
                    lam = (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.germToFunctionField
                      i_V.opensRange ((IsOpenImmersion.ΓIsoTop i_V).hom
                        (representedGlobalSectionsEvaluation U_V.1 s_lam))),
                        ∃ (B_W : {s : Set (dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack) //
                          @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack) s ∧
                          @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack) s}),
                          (∀ (T : Scheme.{u})
                      (pW : StackInGroupoids.Hom (schemeStack T) a.sourceWhole.W.toStack)
                      (hpW : IsRepresentableWith (HoldsViaSome @Etale) pW)
                      (hB : ∀ (T' : Scheme.{u})
                        (g : AlgSpace.ofScheme.obj T' ⟶ AlgSpace.ofScheme.obj T) (t : T'),
                        dmFiniteTypeProperStacks.pointOfScheme a.sourceWhole.W.toStack T'
                          (Pseudofunctor.StrongTrans.vcomp
                            (HodgeAtoms.Stack.ofPresheafHom g.hom) pW) t ∈ B_W.val),
                      ∃ (ψ : T ⟶ U_V.1)
                        (hX_mem : ∀ (T' : Scheme.{u})
                          (g : AlgSpace.ofScheme.obj T' ⟶ AlgSpace.ofScheme.obj T) (t : T'),
                          dmFiniteTypeProperStacks.pointOfScheme a.source.X T'
                            (Pseudofunctor.StrongTrans.vcomp
                              (HodgeAtoms.Stack.ofPresheafHom g.hom)
                              (pW.vcomp (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left))
                            t ∈ r.denseOpen.val),
                        yoneda.map (ψ ≫ i_V) ≫
                            (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.2.1 =
                          homOfStrongTrans
                            (pW.vcomp (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.1.left) ∧
                        let S_X : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor :=
                          ⟨AlgSpace.ofScheme.obj T,
                            pW.vcomp (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left,
                            HodgeAtoms.Stack.compositionRepresentableEtale pW
                              (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left hpW
                              (whole_inclusion_isRepresentableEtale Y W a).1⟩
                        r.sectionData.val (op ⟨S_X, hX_mem⟩) =
                          ((CategoryTheory.toSheafify (etaleTopology a.source.X.toSchPseudofunctor)
                            (structurePresheaf a.source.X.toSchPseudofunctor ⋙
                              forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op S_X))
                            (globalFunctionsMap (yoneda.map ψ) s_lam)) ∧
            ∀ (D : IntegralClosedSubstack a.source)
            (c : sectionOrderChartEtale Y W a D),
            letI : IsIntegral c.U := c.hIntegral
            ∀ (triv₁ : sectionOrderChartTrivialization Y W a M t₁ ht₁ D c)
              (triv₂ : sectionOrderChartTrivialization Y W a M t₂ ht₂ D c)
              (hM : triv₁.Mchart = triv₂.Mchart)
              (_hMiso : hM ▸ triv₁.hMchart = triv₂.hMchart)
              (ρ : substackFunctionField Y W →+* c.U.functionField)
              (hρ : letI : IsIntegral (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1 :=
                  (selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole).2.2
                ∃ (pW : StackInGroupoids.Hom (schemeStack c.U) a.sourceWhole.W.toStack)
                  (e : Spec c.U.functionField ⟶
                    (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1),
                  IsDominant e ∧
                  Nonempty (Pseudofunctor.StrongTrans.Modification
                    (pW.vcomp (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left) c.p) ∧
                  Nonempty (Pseudofunctor.StrongTrans.Modification
                    ((HodgeAtoms.Stack.ofPresheafHom
                      (yoneda.map (c.U.fromSpecStalk (genericPoint c.U)))).vcomp
                      (pW.vcomp (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.1.left))
                    (HodgeAtoms.Stack.ofPresheafHom
                      (yoneda.map e ≫ (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.2.1))) ∧
                  ∀ s : Γ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1, ⊤),
                    ρ (a.fieldIso.symm
                      ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.germToFunctionField ⊤ s)) =
                      (Scheme.ΓSpecIso c.U.functionField).hom (e.appTop s)),
              letI : Nonempty triv₁.O := triv₁.hDense.nonempty.to_subtype
              letI : Nonempty triv₂.O := triv₂.hDense.nonempty.to_subtype
              ρ ((Units.map a.fieldIso.symm.toRingHom.toMonoidHom (Units.mk0 lam hlam_ne) : (substackFunctionField Y W)ˣ) : substackFunctionField Y W) =
                ((Scheme.Modules.trivializationGeneratorRationalUnit triv₂.Mchart triv₂.e
                    triv₂.hDense triv₂.e *
                  (Scheme.Modules.trivializationGeneratorRationalUnit triv₁.Mchart triv₁.e
                    triv₁.hDense (hM.symm ▸ triv₂.e))⁻¹ : c.U.functionFieldˣ) : c.U.functionField) := by
  classical
  obtain ⟨r, hr_sub, hr_ne, hr_eq, hcancel⟩ :=
    exists_unit_ratio_rep_cancel Y W a M t₁ t₂ ht₁ ht₂ r₁ r₂ hr₁ hr₂
  let AS := selectedCoarseDenseAffineOpen a.source a.sourceWhole
  have hV_props := selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole
  let _ : IsIntegral AS.2.2.1 := hV_props.2.2
  let M_c : AlgSpace.{u} := AS.1.left
  let π_S : StackInGroupoids.Hom a.sourceWhole.W.toStack (ofAlgSpace M_c) := AS.2.1.left
  let V_S : Scheme.{u} := AS.2.2.1
  let j_S : yoneda.obj V_S ⟶ M_c.obj := AS.2.2.2.1
  have hDM_W := AS.2.2.2.2.1
  have hSep_W := AS.2.2.2.2.2.1
  have hFT_W := AS.2.2.2.2.2.2.1
  have hc_W := AS.2.2.2.2.2.2.2.1
  have hV_W := AS.2.2.2.2.2.2.2.2.1
  have hj_W := AS.2.2.2.2.2.2.2.2.2.1
  have hd_W := AS.2.2.2.2.2.2.2.2.2.2
  let ι : StackInGroupoids.Hom a.sourceWhole.W.toStack a.source.X :=
    (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left
  have hι_et := (whole_inclusion_isRepresentableEtale Y W a).1
  have hinvI_et := (whole_inclusion_isRepresentableEtale Y W a).2
  let toX : AlgebraicSpaceEtaleObject a.sourceWhole.W.toStack.toSchPseudofunctor →
      AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor := fun S =>
    ⟨S.V, S.v.vcomp ι, HodgeAtoms.Stack.compositionRepresentableEtale S.v ι S.isEtale hι_et⟩
  let ι' : a.sourceWhole.W.toStack.toSchPseudofunctor ⟶ a.source.X.toSchPseudofunctor := ι
  let toX_map : ∀ {S₁ S₂ : AlgebraicSpaceEtaleObject a.sourceWhole.W.toStack.toSchPseudofunctor},
      (S₁ ⟶ S₂) → (toX S₁ ⟶ toX S₂) := fun {S₁ S₂} f =>
    ⟨f.φ, whiskerRightIso (f := S₁.v) (g := HodgeAtoms.Stack.ofPresheafHom f.φ.hom ≫ S₂.v) f.iso ι' ≪≫
      (α_ (HodgeAtoms.Stack.ofPresheafHom f.φ.hom) S₂.v ι')⟩
  let ι_pts : StackPoints a.sourceWhole.W.toStack → StackPoints a.source.X :=
    Quot.map (fun b => ⟨b.S, b.isSpecOfField, (ι.app ⟨op b.S⟩).toFunctor.obj b.x⟩) (by
      rintro x y ⟨L, hL, i, j, ⟨e⟩⟩
      refine ⟨L, hL, i, j, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (ι.naturality i.op.toLoc)).symm.app x.x ≪≫
        (ι.app ⟨op L⟩).toFunctor.mapIso e ≪≫
        (Cat.Hom.toNatIso (ι.naturality j.op.toLoc)).app y.x)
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
  have hι_cont : @Continuous _ _ (StackPoints.instTopologicalSpace a.sourceWhole.W.toStack)
      (StackPoints.instTopologicalSpace a.source.X) ι_pts := by
    refine continuous_iSup_dom.2 fun T => continuous_iSup_dom.2 fun t => ?_
    rw [continuous_coinduced_dom]
    have hfun : ι_pts ∘ StackPoints.ofScheme t =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp t ι) := by
      funext s
      refine Quot.sound ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (a.source.X.toSchPseudofunctor.mapId
          (.mk (op (Spec (T.residueField s)))))).app _ ≪≫
        (Cat.Hom.toNatIso (ι.naturality (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
        (Cat.Hom.toNatIso (a.source.X.toSchPseudofunctor.mapId
          (.mk (op (Spec (T.residueField s)))))).symm.app _
    rw [hfun]
    exact continuous_iSup_rng (i := T)
      (continuous_iSup_rng (i := Pseudofunctor.StrongTrans.vcomp t ι) continuous_coinduced_rng)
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
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points a.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology a.source.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack
  let hHomeo : dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack ≃ₜ
      dmFiniteTypeProperStacks.points a.source.X :=
    Homeomorph.mk ⟨ι_pts, g_pts, hgi, hig⟩ hι_cont hg_cont
  let A_W_set : Set (dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack) :=
    ι_pts ⁻¹' r.denseOpen.val
  have hA_W_open : IsOpen A_W_set := r.denseOpen.2.1.preimage hι_cont
  have hA_W_dense : Dense A_W_set :=
    dense_iff_inter_open.mpr fun U hUo hUne => by
      obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := r.denseOpen.2.2.inter_open_nonempty (ι_pts '' U)
        (hHomeo.isOpenMap _ hUo) (hUne.image _)
      exact ⟨x, hx, hy⟩
  let A_W : {s : Set (dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack) s ∧
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack) s} :=
    ⟨A_W_set, hA_W_open, hA_W_dense⟩
  let ir_X := CategoryTheory.isoSheafify (etaleTopology a.source.X.toSchPseudofunctor)
    (HodgeAtoms.Stack.structurePresheaf_isSheaf a.source.X)
  let ir_W := CategoryTheory.isoSheafify (etaleTopology a.sourceWhole.W.toStack.toSchPseudofunctor)
    (HodgeAtoms.Stack.structurePresheaf_isSheaf a.sourceWhole.W.toStack)
  have htoX_mem : ∀ (S : denseOpenEtaleSubcategory a.sourceWhole.W.toStack A_W),
      ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ (toX S.1).V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) (toX S.1).v) t ∈
          r.denseOpen.val := by
    intro S T g t
    have h1 : dmFiniteTypeProperStacks.pointOfScheme a.source.X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) (toX S.1).v) t =
        ι_pts (dmFiniteTypeProperStacks.pointOfScheme a.sourceWhole.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) S.1.v) t) := by
      refine Quot.sound ⟨Spec (T.residueField t), ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (a.source.X.toSchPseudofunctor.mapId _)).app _ ≪≫
        ((Cat.Hom.toNatIso (ι.naturality (T.fromSpecResidueField t).op.toLoc)).app _).symm ≪≫
        ((Cat.Hom.toNatIso (a.source.X.toSchPseudofunctor.mapId _)).app _).symm
    rw [h1]
    exact S.2 T g t
  let r_W : rationalSectionRepresentative a.sourceWhole.W.toStack
      (SheafOfModules.unit (structureSheaf a.sourceWhole.W.toStack.toSchPseudofunctor)) :=
    { denseOpen := A_W
      sectionData :=
        ⟨fun S => ir_W.hom.app (op S.unop.1)
            (ir_X.inv.app (op (toX S.unop.1)) (r.sectionData.val (op ⟨toX S.unop.1, htoX_mem S.unop⟩))),
          by
            intro S₁ S₂ f
            have hnatW := ConcreteCategory.congr_hom (ir_W.hom.naturality f.unop.hom.op)
              (ir_X.inv.app (op (toX S₁.unop.1))
                (r.sectionData.val (op ⟨toX S₁.unop.1, htoX_mem S₁.unop⟩)))
            have hnatX := ConcreteCategory.congr_hom (ir_X.inv.naturality (toX_map f.unop.hom).op)
              (r.sectionData.val (op ⟨toX S₁.unop.1, htoX_mem S₁.unop⟩))
            have hnat_r := r.sectionData.property
              (show (⟨toX S₂.unop.1, htoX_mem S₂.unop⟩ :
                denseOpenEtaleSubcategory a.source.X r.denseOpen) ⟶
                ⟨toX S₁.unop.1, htoX_mem S₁.unop⟩ from ObjectProperty.homMk (toX_map f.unop.hom)).op
            change (structureSheaf a.source.X.toSchPseudofunctor).obj.map (toX_map f.unop.hom).op _ = _ at hnat_r
            exact hnatW.symm.trans (congrArg (ir_W.hom.app (op S₂.unop.1))
              (hnatX.symm.trans (congrArg (ir_X.inv.app (op (toX S₂.unop.1))) hnat_r)))⟩ }
  obtain ⟨e_coarse, he_coarse, -⟩ :=
    coarsePair_allRegularGerms a.source a.sourceWhole M_c hDM_W hSep_W hFT_W π_S hc_W
      V_S hV_W j_S hj_W hd_W
  let lam : V_S.functionField := e_coarse.symm (rationalSection.mk r_W)
  obtain ⟨U_V, i_V, hi_V, s_lam, hlam_eq⟩ := coarsePair_allRegularGerms_exists_germRepr hV_W lam
  let _ : IsOpenImmersion i_V := hi_V
  let _ : Nonempty U_V.1 := U_V.2.2
  let _ : Nonempty i_V.opensRange :=
    Nonempty.map (fun x : U_V.1 =>
      (⟨i_V x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i_V.opensRange)) U_V.2.2
  have hrW_eq_coarse : rationalSection.mk r_W =
      coarsePairSectionToRationalGerm a.source a.sourceWhole M_c hDM_W hSep_W hFT_W π_S hc_W
        V_S hV_W j_S hj_W hd_W U_V i_V
        (coarsePairPointPreimage_open_dense a.source a.sourceWhole M_c hDM_W hSep_W hFT_W π_S hc_W
          V_S hV_W j_S hj_W hd_W U_V i_V)
        (coarsePairPullback_imageContainment a.source a.sourceWhole M_c hDM_W hSep_W hFT_W π_S hc_W
          V_S hV_W j_S hj_W hd_W U_V i_V
          (coarsePairPointPreimage_open_dense a.source a.sourceWhole M_c hDM_W hSep_W hFT_W π_S hc_W
            V_S hV_W j_S hj_W hd_W U_V i_V)) s_lam := by
    exact (e_coarse.apply_symm_apply (rationalSection.mk r_W)).symm.trans
      ((congrArg e_coarse hlam_eq).trans (he_coarse U_V i_V s_lam))
  obtain ⟨B_W, hB_W_sub_inter, hB_W_eq⟩ :=
    coarsePairSectionToRationalGerm_agreement_of_mk_eq a.source a.sourceWhole M_c
      hDM_W hSep_W hFT_W π_S hc_W V_S hV_W j_S hj_W hd_W U_V i_V _ _ s_lam r_W hrW_eq_coarse
  let jU : yoneda.obj U_V.1 ⟶ M_c.obj := yoneda.map i_V ≫ j_S
  have hJU : (@IsOpenImmersion).presheaf jU :=
    MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map_iff.mpr (inferInstance : IsOpenImmersion i_V)) hj_W
  have : Mono jU := by
    apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hJU
    intro _ _ g _; exact inferInstance
  have hLift_jU : ∀ (S : denseOpenEtaleSubcategory a.sourceWhole.W.toStack B_W),
      ∃ φ : S.1.V.obj ⟶ yoneda.obj U_V.1,
        φ ≫ jU = homOfStrongTrans (S.1.v.vcomp π_S) := by
    intro S
    have hRange_S : ∀ (T' : Scheme.{u}) (g : yoneda.obj T' ⟶ S.1.V.obj),
        Set.range (𝟙 T') ⊆ Set.range (hJU.rep.snd (g ≫ homOfStrongTrans (S.1.v.vcomp π_S))) :=
      coarsePairPullback_imageContainment a.source a.sourceWhole M_c hDM_W hSep_W hFT_W π_S hc_W
        V_S hV_W j_S hj_W hd_W U_V i_V
        (coarsePairPointPreimage_open_dense a.source a.sourceWhole M_c hDM_W hSep_W hFT_W π_S hc_W
          V_S hV_W j_S hj_W hd_W U_V i_V)
        hJU ⟨S.1, fun T' g t => (hB_W_sub_inter (S.2 T' g t)).2⟩
    have hImg_S : Subfunctor.range (homOfStrongTrans (S.1.v.vcomp π_S)) ≤ Subfunctor.range jU := by
      intro T' y hy
      obtain ⟨x, rfl⟩ := hy
      let c_m := homOfStrongTrans (S.1.v.vcomp π_S)
      let g : yoneda.obj T'.unop ⟶ M_c.obj := yonedaEquiv.symm x ≫ c_m
      let _ : IsOpenImmersion (hJU.rep.snd g) := hJU.property_snd g
      let l := IsOpenImmersion.lift (hJU.rep.snd g) (𝟙 T'.unop) (hRange_S T'.unop (yonedaEquiv.symm x))
      have hl : l ≫ hJU.rep.snd g = 𝟙 T'.unop := IsOpenImmersion.lift_fac _ _ _
      have hfac : yoneda.map (l ≫ hJU.rep.fst' g) ≫ jU = g := by
        rw [CategoryTheory.Functor.map_comp, Category.assoc, hJU.rep.map_fst', hJU.rep.w,
          ← CategoryTheory.Functor.map_comp_assoc, hl, yoneda.map_id, Category.id_comp]
      refine ⟨l ≫ hJU.rep.fst' g, ?_⟩
      simpa only [g, yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply] using
        congrArg yonedaEquiv hfac
    refine ⟨Subfunctor.lift (homOfStrongTrans (S.1.v.vcomp π_S)) hImg_S ≫ inv (Subfunctor.toRange jU), ?_⟩
    rw [Category.assoc]
    have hinv_fac : inv (Subfunctor.toRange jU) ≫ jU = (Subfunctor.range jU).ι := by
      calc inv (Subfunctor.toRange jU) ≫ jU
          = inv (Subfunctor.toRange jU) ≫ (Subfunctor.toRange jU ≫ (Subfunctor.range jU).ι) :=
            congrArg (fun k => inv (Subfunctor.toRange jU) ≫ k) (Subfunctor.toRange_ι jU).symm
        _ = (Subfunctor.range jU).ι := IsIso.inv_hom_id_assoc _ _
    rw [hinv_fac, Subfunctor.lift_ι]
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have hs0 : s_lam = 0 := by
      have h1 : V_S.germToFunctionField i_V.opensRange
          ((IsOpenImmersion.ΓIsoTop i_V).hom (representedGlobalSectionsEvaluation U_V.1 s_lam)) = 0 :=
        hlam_eq.symm.trans h0
      have h2 := V_S.germToFunctionField_injective i_V.opensRange (h1.trans (map_zero _).symm)
      have h3 : representedGlobalSectionsEvaluation U_V.1 s_lam = 0 := by
        have h := congrArg (IsOpenImmersion.ΓIsoTop i_V).inv h2
        simpa using h
      exact (representedGlobalSectionsEvaluation U_V.1).injective (h3.trans (map_zero _).symm)
    let B_X : {s : Set (dmFiniteTypeProperStacks.points a.source.X) //
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) s} :=
      ⟨g_pts ⁻¹' B_W.val, B_W.2.1.preimage hg_cont,
        dense_iff_inter_open.mpr fun U hUo hUne => by
          obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := B_W.2.2.inter_open_nonempty (g_pts '' U)
            (hHomeo.symm.isOpenMap _ hUo) (hUne.image _)
          exact ⟨x, hx, hy⟩⟩
    have hr0 : rationalSection.mk r = zeroRationalSection a.source.X
        (SheafOfModules.unit (structureSheaf a.source.X.toSchPseudofunctor)) := by
      apply rationalSection.sound
      refine ⟨B_X, fun p hp => ⟨by
          have hx : g_pts p ∈ A_W_set := (hB_W_sub_inter hp).1
          change ι_pts (g_pts p) ∈ r.denseOpen.val at hx
          rwa [hig p] at hx,
        Set.mem_univ p⟩, fun V => ?_⟩
      have hV_W_et : IsRepresentableWith (HoldsViaSome @Etale) (V.unop.1.v.vcomp invI) :=
        HodgeAtoms.Stack.compositionRepresentableEtale V.unop.1.v invI V.unop.1.isEtale hinvI_et
      let VW : AlgebraicSpaceEtaleObject a.sourceWhole.W.toStack.toSchPseudofunctor :=
        ⟨V.unop.1.V, V.unop.1.v.vcomp invI, hV_W_et⟩
      have hVW_B : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ VW.V) (t : T),
          dmFiniteTypeProperStacks.pointOfScheme a.sourceWhole.W.toStack T
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) VW.v) t ∈ B_W.val := by
        intro T g t
        have hpt : dmFiniteTypeProperStacks.pointOfScheme a.sourceWhole.W.toStack T
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) VW.v) t =
            g_pts (dmFiniteTypeProperStacks.pointOfScheme a.source.X T
              (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) V.unop.1.v) t) := by
          refine Quot.sound ⟨Spec (T.residueField t), ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            𝟙 _, 𝟙 _, ⟨?_⟩⟩
          exact (Cat.Hom.toNatIso (a.sourceWhole.W.toStack.toSchPseudofunctor.mapId _)).app _ ≪≫
            ((Cat.Hom.toNatIso (invI.naturality (T.fromSpecResidueField t).op.toLoc)).app _).symm ≪≫
            ((Cat.Hom.toNatIso (a.sourceWhole.W.toStack.toSchPseudofunctor.mapId _)).app _).symm
        rw [hpt]
        exact V.unop.2 T g t
      obtain ⟨φ_VW, hφ_VW⟩ := hLift_jU ⟨VW, hVW_B⟩
      have heqV := hB_W_eq (op ⟨VW, hVW_B⟩) φ_VW hφ_VW
      let rVW : (structureSheaf a.source.X.toSchPseudofunctor).obj.obj (op (toX VW)) :=
        r.sectionData.val (op ⟨toX VW, htoX_mem ⟨VW, fun T g t => (hB_W_sub_inter (hVW_B T g t)).1⟩⟩)
      have hzero_rhs : ir_W.hom.app (op VW) (ir_X.inv.app (op (toX VW)) rVW) = 0 :=
        heqV.trans
          ((congrArg ((CategoryTheory.toSheafify
              (etaleTopology a.sourceWhole.W.toStack.toSchPseudofunctor)
              (structurePresheaf a.sourceWhole.W.toStack.toSchPseudofunctor ⋙
                forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op VW))
            ((congrArg (globalFunctionsMap φ_VW) hs0).trans (map_zero _))).trans
            (map_zero _))
      have hzero_X : rVW = 0 := by
        have h1 := ((ir_W.app (op VW)).ringCatIsoToRingEquiv).injective (hzero_rhs.trans (map_zero _).symm)
        exact ((ir_X.app (op (toX VW))).symm.ringCatIsoToRingEquiv).injective (h1.trans (map_zero _).symm)
      let vV : (ofAlgSpace V.unop.1.V).toSchPseudofunctor ⟶ a.source.X.toSchPseudofunctor := V.unop.1.v
      let invI' : a.source.X.toSchPseudofunctor ⟶ a.sourceWhole.W.toStack.toSchPseudofunctor := invI
      have hinvI_ι : (invI' ≫ ι') = 𝟙 a.source.X.toSchPseudofunctor :=
        a.sourceWhole.W.lift_comp_inclusion (Pseudofunctor.StrongTrans.id _) (fun T w => by
          rw [a.source_is_whole]; trivial)
      let kV : toX VW ⟶ V.unop.1 := ⟨𝟙 V.unop.1.V,
        (α_ vV invI' ι') ≪≫
          whiskerLeftIso vV (eqToIso hinvI_ι) ≪≫
          (ρ_ vV) ≪≫
          (𝟙 V.unop.1 : V.unop.1 ⟶ V.unop.1).iso⟩
      have hnat_r := r.sectionData.property
        (show (⟨toX VW, htoX_mem ⟨VW, fun T g t => (hB_W_sub_inter (hVW_B T g t)).1⟩⟩ :
          denseOpenEtaleSubcategory a.source.X r.denseOpen) ⟶
          ⟨V.unop.1, fun T g t => by
            have hx : g_pts _ ∈ A_W_set := (hB_W_sub_inter (V.unop.2 T g t)).1
            exact Eq.mp (congrArg (· ∈ r.denseOpen.val) (hig _)) hx⟩ from ObjectProperty.homMk kV).op
      change (structureSheaf a.source.X.toSchPseudofunctor).obj.map kV.op _ = rVW at hnat_r
      rw [hzero_X] at hnat_r
      have hinj : Function.Injective ((structureSheaf a.source.X.toSchPseudofunctor).obj.map kV.op) := by
        intro x₁ x₂ hx
        apply ((ir_X.app (op V.unop.1)).symm.ringCatIsoToRingEquiv).injective
        have hnat_inv := ir_X.inv.naturality kV.op
        have hid : ∀ z : globalFunctions V.unop.1.V.obj,
            (structurePresheaf a.source.X.toSchPseudofunctor).map kV.op z = z := fun z => by
          apply Subtype.ext; funext j; erw [globalFunctionsMap_apply_val]
          change z.1 (Functor.elementsMk V.unop.1.V.obj j.1 j.2) = z.1 j
          rfl
        have h1 := (ConcreteCategory.congr_hom hnat_inv x₁).trans (hid _)
        have h2 := (ConcreteCategory.congr_hom hnat_inv x₂).trans (hid _)
        exact h1.symm.trans ((congrArg (ir_X.inv.app (op (toX VW))) hx).trans h2)
      exact hinj (hnat_r.trans (map_zero _).symm)
    exact hr_ne hr0
  have hB_W_sub_spec : ∀ (T : Scheme.{u})
      (pW : StackInGroupoids.Hom (schemeStack T) a.sourceWhole.W.toStack)
      (hpW : IsRepresentableWith (HoldsViaSome @Etale) pW)
      (hB : ∀ (T' : Scheme.{u}) (g : AlgSpace.ofScheme.obj T' ⟶ AlgSpace.ofScheme.obj T) (t : T'),
        dmFiniteTypeProperStacks.pointOfScheme a.sourceWhole.W.toStack T'
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) pW) t ∈ B_W.val),
      ∃ (ψ : T ⟶ U_V.1)
        (hX_mem : ∀ (T' : Scheme.{u}) (g : AlgSpace.ofScheme.obj T' ⟶ AlgSpace.ofScheme.obj T) (t : T'),
          dmFiniteTypeProperStacks.pointOfScheme a.source.X T'
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)
              (pW.vcomp ι)) t ∈ r.denseOpen.val),
        yoneda.map (ψ ≫ i_V) ≫ AS.2.2.2.1 =
          homOfStrongTrans (pW.vcomp AS.2.1.left) ∧
        let S_X : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor :=
          ⟨AlgSpace.ofScheme.obj T, pW.vcomp ι,
            HodgeAtoms.Stack.compositionRepresentableEtale pW ι hpW hι_et⟩
        r.sectionData.val (op ⟨S_X, hX_mem⟩) =
          ((CategoryTheory.toSheafify (etaleTopology a.source.X.toSchPseudofunctor)
            (structurePresheaf a.source.X.toSchPseudofunctor ⋙
              forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op S_X))
            (globalFunctionsMap (yoneda.map ψ) s_lam) := by
    intro T pW hpW hB
    let S_W : AlgebraicSpaceEtaleObject a.sourceWhole.W.toStack.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj T, pW, hpW⟩
    have hSW_AW : ∀ (T' : Scheme.{u}) (g : AlgSpace.ofScheme.obj T' ⟶ S_W.V) (t : T'),
        dmFiniteTypeProperStacks.pointOfScheme a.sourceWhole.W.toStack T'
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) S_W.v) t ∈ A_W.val :=
      fun T' g t => (hB_W_sub_inter (hB T' g t)).1
    have hX_mem := htoX_mem ⟨S_W, hSW_AW⟩
    obtain ⟨lift_SW, hlift_fac⟩ := hLift_jU ⟨S_W, hB⟩
    let ψ : T ⟶ U_V.1 := yoneda.preimage lift_SW
    have hψ_eq : yoneda.map ψ = lift_SW := yoneda.map_preimage _
    refine ⟨ψ, hX_mem, ?_, ?_⟩
    · rw [CategoryTheory.Functor.map_comp, Category.assoc]
      exact (congrArg (· ≫ jU) hψ_eq).trans hlift_fac
    · have heq := hB_W_eq (op ⟨S_W, hB⟩) lift_SW hlift_fac
      have hto : (CategoryTheory.toSheafify (etaleTopology a.sourceWhole.W.toStack.toSchPseudofunctor)
          (structurePresheaf a.sourceWhole.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op S_W) = ir_W.hom.app (op S_W) :=
        (congrArg (fun t => t.app (op S_W))
          (CategoryTheory.isoSheafify_hom
            (etaleTopology a.sourceWhole.W.toStack.toSchPseudofunctor)
            (HodgeAtoms.Stack.structurePresheaf_isSheaf a.sourceWhole.W.toStack))).symm
      have heq' : ir_W.hom.app (op S_W)
          (ir_X.inv.app (op (toX S_W)) (r.sectionData.val (op ⟨toX S_W, hX_mem⟩))) =
          ir_W.hom.app (op S_W) (globalFunctionsMap lift_SW s_lam) :=
        heq.trans (ConcreteCategory.congr_hom hto _)
      have hpres : ir_X.inv.app (op (toX S_W)) (r.sectionData.val (op ⟨toX S_W, hX_mem⟩)) =
          globalFunctionsMap (yoneda.map ψ) s_lam := by
        rw [hψ_eq]
        exact ((ir_W.app (op S_W)).ringCatIsoToRingEquiv).injective heq'
      have hfinal := congrArg (ir_X.hom.app (op (toX S_W))) hpres
      have hcancel : ir_X.hom.app (op (toX S_W))
          (ir_X.inv.app (op (toX S_W)) (r.sectionData.val (op ⟨toX S_W, hX_mem⟩))) =
          r.sectionData.val (op ⟨toX S_W, hX_mem⟩) :=
        congr($(ir_X.inv_hom_id).app (op (toX S_W)) _)
      have htoX : ir_X.hom.app (op (toX S_W)) =
          (CategoryTheory.toSheafify (etaleTopology a.source.X.toSchPseudofunctor)
            (structurePresheaf a.source.X.toSchPseudofunctor ⋙
              forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op (toX S_W)) :=
        congrArg (fun t => t.app (op (toX S_W)))
          (CategoryTheory.isoSheafify_hom
            (etaleTopology a.source.X.toSchPseudofunctor)
            (HodgeAtoms.Stack.structurePresheaf_isSheaf a.source.X))
      exact hcancel.symm.trans (hfinal.trans (ConcreteCategory.congr_hom htoX _))
  refine ⟨r, hr_sub, hr_ne, hr_eq, hcancel,
    U_V, i_V, hi_V, s_lam, lam, hlam_ne, hlam_eq, B_W, hB_W_sub_spec, ?_⟩
  intro D c triv₁ triv₂ hM hMiso ρ hρ
  have : IsIntegral c.U := c.hIntegral
  obtain ⟨pW, e, hDom_e, hLift, hCoarse, hρ_germ⟩ := hρ
  exact chart_eval_eq_trivialization_ratio Y W a M t₁ t₂ ht₁ ht₂ r₁ r₂ hr₁ hr₂ r hr_sub hr_eq
    hV_props.2.2 U_V i_V s_lam lam hlam_eq B_W hB_W_sub_spec D c triv₁ triv₂ hM hMiso ρ
    pW e hDom_e hLift hCoarse hρ_germ

/-- The ratio unit of two nonzero rational sections evaluates on every chart as the ratio of their
trivialization generators. -/
@[blueprint "exists_unit_eq_chart_ratio"]
theorem exists_unit_eq_chartRatio
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor) M]
    (t₁ t₂ : rationalSection a.source.X M)
    (ht₁ : t₁ ≠ zeroRationalSection a.source.X M)
    (ht₂ : t₂ ≠ zeroRationalSection a.source.X M) :
    ∃ f : (substackFunctionField Y W)ˣ,
      ∀ (D : IntegralClosedSubstack a.source)
        (c : sectionOrderChartEtale Y W a D),
        letI : IsIntegral c.U := c.hIntegral
        ∀ (triv₁ : sectionOrderChartTrivialization Y W a M t₁ ht₁ D c)
          (triv₂ : sectionOrderChartTrivialization Y W a M t₂ ht₂ D c)
          (hM : triv₁.Mchart = triv₂.Mchart)
          (_hMiso : hM ▸ triv₁.hMchart = triv₂.hMchart)
          (ρ : substackFunctionField Y W →+* c.U.functionField)
          (hρ : letI : IsIntegral (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1 :=
              (selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole).2.2
            ∃ (pW : StackInGroupoids.Hom (schemeStack c.U) a.sourceWhole.W.toStack)
              (e : Spec c.U.functionField ⟶
                (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1),
              IsDominant e ∧
              Nonempty (Pseudofunctor.StrongTrans.Modification
                (pW.vcomp (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left) c.p) ∧
              Nonempty (Pseudofunctor.StrongTrans.Modification
                ((HodgeAtoms.Stack.ofPresheafHom
                  (yoneda.map (c.U.fromSpecStalk (genericPoint c.U)))).vcomp
                  (pW.vcomp (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.1.left))
                (HodgeAtoms.Stack.ofPresheafHom
                  (yoneda.map e ≫ (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.2.1))) ∧
              ∀ s : Γ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1, ⊤),
                ρ (a.fieldIso.symm
                    ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.germToFunctionField ⊤ s)) =
                  (Scheme.ΓSpecIso c.U.functionField).hom (e.appTop s)),
          letI : Nonempty triv₁.O := triv₁.hDense.nonempty.to_subtype
          letI : Nonempty triv₂.O := triv₂.hDense.nonempty.to_subtype
          ρ (f : substackFunctionField Y W) =
            ((Scheme.Modules.trivializationGeneratorRationalUnit triv₂.Mchart triv₂.e
                triv₂.hDense triv₂.e *
              (Scheme.Modules.trivializationGeneratorRationalUnit triv₁.Mchart triv₁.e
                triv₁.hDense (hM.symm ▸ triv₂.e))⁻¹ : c.U.functionFieldˣ) :
              c.U.functionField) := by
  letI : IsIntegral (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole).2.2
  have hex : ∀ s : rationalSection a.source.X M,
      ∃ r : rationalSectionRepresentative a.source.X M, rationalSection.mk r = s :=
    fun s => rationalSection.inductionOn s (fun r => ⟨r, rfl⟩)
  obtain ⟨r₁, hr₁⟩ := hex t₁
  obtain ⟨r₂, hr₂⟩ := hex t₂
  obtain ⟨r, hr_sub, hr_ne, hr_eq, -,
    U_V, i_V, hi_V, s_lam, lam, hlam_ne, hlam_eq, B_W, hB_W_sub_spec, hcomp⟩ :=
      exists_unit_eq_chartRatioData Y W a M t₁ t₂ ht₁ ht₂ r₁ r₂ hr₁ hr₂
  exact ⟨Units.map a.fieldIso.symm.toRingHom.toMonoidHom (Units.mk0 lam hlam_ne), hcomp⟩


end HodgeAtoms.Stack
