module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.normal_components.irreducible_component_open_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_points_open
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.points_map_continuous_exists_unique
import HodgeAtoms.Nodes.def.chow.stack_point_of_scheme.api.ofScheme_precomp
import Hironaka.Resolution.Algebraic.Kol07.Thm36.Identification
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_etale_chart_public.sectionOrderChartEtale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u


/-- Existence of an integral étale chart over the generic point of an integral closed
substack of the normalization source. -/
@[blueprint "section_order_chart_data_etale_chart"]
theorem sectionOrderChartEtale_exists
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (D : IntegralClosedSubstack a.source) :
    Nonempty (sectionOrderChartEtale Y W a D) := by
  classical
  obtain ⟨U, p, hpEt, hpSurj⟩ := a.sourceWhole.isDeligneMumford.exists_etale_atlas
  have hNormal : IsNormalScheme U := a.normal U p hpEt hpSurj
  letI : IsNormalScheme U := hNormal
  let fU : U ⟶ B := a.source.str ((p.app (.mk (Opposite.op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
  have hUToB : LocallyOfFiniteType fU :=
    chart_locallyOfFiniteType a.source a.sourceWhole.isFiniteType U p hpEt
  letI : LocallyOfFiniteType fU := hUToB
  letI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian fU
  have hnormal : ∀ x : U,
      IsDomain (U.presheaf.stalk x) ∧ IsIntegrallyClosed (U.presheaf.stalk x) := by
    intro x
    exact ⟨inferInstance, inferInstance⟩
  let atlas : SmoothAtlas a.source.X.toSchPseudofunctor :=
    { U := U
      map := p
      isSmooth := ⟨hpEt.1, hpEt.2.1, fun T t => by
        obtain ⟨R, π, hπ⟩ := hpEt.2.2 T t
        have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
        exact ⟨R, π, inferInstance⟩⟩
      isSurjective := hpSurj }
  have hAtlasSurj : Function.Surjective
      (fun x : U => dmFiniteTypeProperStacks.pointOfScheme a.source.X U p x) :=
    (points_atlas_and_space_agreement.2 atlas).2.2
  obtain ⟨U_D, p_D, hD_et, hD_surj⟩ := D.etaleAtlas_exists
  have etaleToSmooth {X : StackInGroupoids.{u}} {T : Scheme.{u}}
      (q : StackInGroupoids.Hom (schemeStack T) X)
      (hq : IsRepresentableWith (HoldsViaSome @Etale) q) :
      IsRepresentableWith (HoldsViaSome @Smooth) q := by
    refine ⟨hq.1, hq.2.1, ?_⟩
    intro T' t
    obtain ⟨R, hR⟩ := hq.2.2 T' t
    obtain ⟨π, hπ⟩ := hR
    refine ⟨R, ⟨π, ?_⟩⟩
    haveI : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact inferInstance
  let atlasD : SmoothAtlas D.W.toStack.toSchPseudofunctor :=
    { U := U_D
      map := p_D
      isSmooth := etaleToSmooth p_D hD_et
      isSurjective := hD_surj }
  have hAtlasDSurj : Function.Surjective
      (fun x : U_D => dmFiniteTypeProperStacks.pointOfScheme D.W.toStack U_D p_D x) :=
    (points_atlas_and_space_agreement.2 atlasD).2.2
  obtain ⟨η, hη⟩ := HodgeAtoms.Stack.integral_points_generic D
  obtain ⟨u_D, hu_D⟩ := hAtlasDSurj η
  obtain ⟨u, hu⟩ := hAtlasSurj
    (dmFiniteTypeProperStacks.pointOfScheme a.source.X U_D
      (Pseudofunctor.StrongTrans.vcomp p_D
        (ClosedSubstack.inclusionOver a.source D.W).left) u_D)

  let C : Set U := irreducibleComponent u
  have hC : C ∈ irreducibleComponents U := by
    exact irreducibleComponent_mem_irreducibleComponents _
  obtain ⟨hCOpen, hCIntegral, hCNormal⟩ :=
    irreducible_component_open_integral U hnormal C hC
  let I : U.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal
    ⟨C, isClosed_of_mem_irreducibleComponents C hC⟩
  let V : Scheme := I.subscheme
  let j : V ⟶ U := I.subschemeι
  have hReducedU : IsReduced U := by
    have hStalk : ∀ x : U, IsReduced (U.presheaf.stalk x) := fun _ => inferInstance
    exact isReduced_of_isReduced_stalk U
  letI : IsReduced U := hReducedU
  have hRangeJ : Set.range j = C := by
    change Set.range I.subschemeι = C
    rw [Scheme.IdealSheafData.range_subschemeι]
    rfl
  have hRangeJOpen : IsOpen (Set.range j) := hRangeJ ▸ hCOpen
  have hJOpen : IsOpenImmersion j :=
    Hironaka.Resolution.isOpenImmersion_of_isClosedImmersion_of_isOpen_range j hRangeJOpen
  letI : IsOpenImmersion j := hJOpen
  have huC : u ∈ C := by
    exact mem_irreducibleComponent
  have huRangeJ : u ∈ Set.range j := by
    rw [hRangeJ]
    exact huC
  obtain ⟨u_V, hu_V⟩ := huRangeJ

  let jMap : StackInGroupoids.Hom (schemeStack V) (schemeStack U) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map j)
  have hJEt : IsRepresentableWith (HoldsViaSome @Etale) jMap :=
    HodgeAtoms.Stack.schemeMap_isRepresentableWith j inferInstance
  let p_V : StackInGroupoids.Hom (schemeStack V) a.source.X :=
    Pseudofunctor.StrongTrans.vcomp jMap p
  have hp_V : IsRepresentableWith (HoldsViaSome @Etale) p_V :=
    HodgeAtoms.Stack.compositionRepresentableEtale jMap p hJEt hpEt
  let fV : V ⟶ B := a.source.str ((p_V.app (.mk (Opposite.op V))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩))
  have hVToB : LocallyOfFiniteType fV :=
    chart_locallyOfFiniteType a.source a.sourceWhole.isFiniteType V p_V hp_V
  letI : LocallyOfFiniteType fV := hVToB
  have hLocallyNoetherianV : IsLocallyNoetherian V :=
    LocallyOfFiniteType.isLocallyNoetherian fV
  have hSchemeDM : IsDeligneMumford (schemeStack V) :=
    HodgeAtoms.Stack.schemeStack_isDeligneMumford V
  obtain ⟨fPts, ⟨hfPts, hfPtsEq⟩, -⟩ :=
    HodgeAtoms.Stack.points_map_continuous_existsUnique p_V

  let idMap : StackInGroupoids.Hom (schemeStack V) (schemeStack V) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 V))
  have hIdSmooth : IsRepresentableWith (HoldsViaSome @Smooth) idMap :=
    HodgeAtoms.Stack.schemeMap_isRepresentableWith (𝟙 V) inferInstance
  have hIdSurj : IsRepresentableWith (HoldsViaSome @Surjective) idMap :=
    HodgeAtoms.Stack.schemeMap_isRepresentableWith (𝟙 V) inferInstance
  let atlasV : SmoothAtlas (schemeStack V).toSchPseudofunctor :=
    { U := V
      map := idMap
      isSmooth := hIdSmooth
      isSurjective := hIdSurj }
  let qV : V → dmFiniteTypeProperStacks.points (schemeStack V) :=
    dmFiniteTypeProperStacks.pointOfScheme (schemeStack V) V idMap
  have hAtlasV := points_atlas_and_space_agreement.2 atlasV
  have hp_V_flat : IsRepresentableWith
      (HoldsViaSome (fun {T₁ T₂ : Scheme.{u}} (f : T₁ ⟶ T₂) =>
        Flat f ∧ LocallyOfFinitePresentation f)) p_V := by
    refine ⟨hp_V.1, hp_V.2.1, ?_⟩
    intro T t
    obtain ⟨R, hR⟩ := hp_V.2.2 T t
    obtain ⟨π, hπ⟩ := hR
    refine ⟨R, ⟨π, ?_⟩⟩
    haveI : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨inferInstance, inferInstance⟩
  have hOpenMap : IsOpenMap (StackPoints.ofScheme p_V) :=
    HodgeAtoms.Stack.etaleAtlas_isOpenMap p_V hp_V_flat
  have hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points a.source.X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack V)) (fPts ⁻¹' A) := by
    intro A hAOpen hADense
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack V)) :=
      dmFiniteTypeProperStacks.pointsTopology (schemeStack V)
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points a.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology a.source.X
    apply (@dense_iff_inter_open _
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack V)) (fPts ⁻¹' A)).2
    intro O hOOpen hONonempty
    have hPreOpen : IsOpen (qV ⁻¹' O) := hAtlasV.1.isOpen_preimage O hOOpen
    have hPreNonempty : (qV ⁻¹' O).Nonempty := by
      obtain ⟨x, hx⟩ := hONonempty
      obtain ⟨z, hz⟩ := hAtlasV.2.2 x
      have hz' : qV z = x := by simpa [qV, atlasV] using hz
      exact ⟨z, by simpa [hz'] using hx⟩
    have hImageOpen : IsOpen (StackPoints.ofScheme p_V '' (qV ⁻¹' O)) :=
      hOpenMap _ hPreOpen
    have hImageNonempty : (StackPoints.ofScheme p_V '' (qV ⁻¹' O)).Nonempty := by
      obtain ⟨z, hz⟩ := hPreNonempty
      exact ⟨StackPoints.ofScheme p_V z, ⟨z, hz, rfl⟩⟩
    obtain ⟨y, hyImage, hyA⟩ :=
      ((@dense_iff_inter_open _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) A).mp
        hADense) _ hImageOpen hImageNonempty
    obtain ⟨z, hzO, hzImage⟩ := hyImage
    have hIdComp : StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.vcomp idMap p_V) z = StackPoints.ofScheme p_V z :=
      (StackPoints.ofScheme_precomp p_V (𝟙 V) z).trans (by simp)
    have hfz : fPts (qV z) = StackPoints.ofScheme p_V z := by
      change fPts (dmFiniteTypeProperStacks.pointOfScheme
        (schemeStack V) V idMap z) = StackPoints.ofScheme p_V z
      rw [hfPtsEq V idMap z]
      change StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.vcomp idMap p_V) z = StackPoints.ofScheme p_V z
      exact hIdComp
    refine ⟨qV z, hzO, ?_⟩
    change fPts (qV z) ∈ A
    rw [hfz, hzImage]
    exact hyA

  have hChart : Nonempty (sectionOrderChartEtale Y W a D) := by
    refine ⟨{
      U := V
      p := p_V
      hp := hp_V
      hSchemeDM := hSchemeDM
      fPts := fPts
      hfPts := hfPts
      hfPtsEq := hfPtsEq
      hPullDense := hPullDense
      hIntegral := hCIntegral
      hLocallyNoetherian := hLocallyNoetherianV
      u := u_V
      hGeneric := ?_ }⟩
    refine ⟨U_D, p_D, u_D, ?_, ?_⟩
    · simpa only [← hu_D] using hη
    · calc
        dmFiniteTypeProperStacks.pointOfScheme a.source.X V p_V u_V =
            dmFiniteTypeProperStacks.pointOfScheme a.source.X U p (j u_V) := by
              exact (StackPoints.ofScheme_precomp p j u_V).trans (by rfl)
        _ = dmFiniteTypeProperStacks.pointOfScheme a.source.X U p u := by rw [hu_V]
        _ = dmFiniteTypeProperStacks.pointOfScheme a.source.X U_D
              (Pseudofunctor.StrongTrans.vcomp p_D
                (ClosedSubstack.inclusionOver a.source D.W).left) u_D := hu
  exact hChart

end HodgeAtoms.Stack.IntegralSubstack
