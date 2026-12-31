module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_finite_support_child2
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled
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
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- An étale chart pulls dense open subsets back to dense subsets of its point space. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.section_order_finite_support_child2_charts.0.HodgeAtoms.Stack.IntegralSubstack.etaleChart_pullDense"]
lemma etaleChart_pullDense {X : StackInGroupoids.{u}} {V : Scheme.{u}}
    (pV : StackInGroupoids.Hom (schemeStack V) X)
    (hpV : IsRepresentableWith (HoldsViaSome @Etale) pV)
    (fPts : dmFiniteTypeProperStacks.points (schemeStack V) → dmFiniteTypeProperStacks.points X)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (schemeStack V)) (x : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme (schemeStack V) T t x) =
        dmFiniteTypeProperStacks.pointOfScheme X T (Pseudofunctor.StrongTrans.vcomp t pV) x)
    (A : Set (dmFiniteTypeProperStacks.points X))
    (_hAOpen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) A)
    (hADense : @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) A) :
    @Dense _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack V)) (fPts ⁻¹' A) := by
  let : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack V)) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeStack V)
  let : TopologicalSpace (dmFiniteTypeProperStacks.points X) :=
    dmFiniteTypeProperStacks.pointsTopology X
  have hpV_flat : IsRepresentableWith
      (HoldsViaSome (fun {T₁ T₂ : Scheme.{u}} (f : T₁ ⟶ T₂) =>
        Flat f ∧ LocallyOfFinitePresentation f)) pV := by
    refine ⟨hpV.1, hpV.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hpV.2.2 T t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance, inferInstance⟩
  have hOpenMap : IsOpenMap (StackPoints.ofScheme pV) :=
    HodgeAtoms.Stack.etaleAtlas_isOpenMap pV hpV_flat
  let idMap : StackInGroupoids.Hom (schemeStack V) (schemeStack V) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 V))
  let atlasV : SmoothAtlas (schemeStack V).toSchPseudofunctor :=
    { U := V
      map := idMap
      isSmooth := HodgeAtoms.Stack.schemeMap_isRepresentableWith (𝟙 V) inferInstance
      isSurjective := HodgeAtoms.Stack.schemeMap_isRepresentableWith (𝟙 V) inferInstance }
  let qV : V → dmFiniteTypeProperStacks.points (schemeStack V) :=
    dmFiniteTypeProperStacks.pointOfScheme (schemeStack V) V idMap
  have hAtlasV := points_atlas_and_space_agreement.2 atlasV
  apply (@dense_iff_inter_open _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack V)) (fPts ⁻¹' A)).2
  intro O hOOpen hONonempty
  have hPreOpen : IsOpen (qV ⁻¹' O) := hAtlasV.1.isOpen_preimage O hOOpen
  have hPreNonempty : (qV ⁻¹' O).Nonempty := by
    obtain ⟨x, hx⟩ := hONonempty
    obtain ⟨z, hz⟩ := hAtlasV.2.2 x
    exact ⟨z, by simpa [qV, atlasV, hz] using hx⟩
  have hImageOpen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X)
      (StackPoints.ofScheme pV '' (qV ⁻¹' O)) := hOpenMap _ hPreOpen
  have hImageNonempty : (StackPoints.ofScheme pV '' (qV ⁻¹' O)).Nonempty := by
    obtain ⟨z, hz⟩ := hPreNonempty
    exact ⟨StackPoints.ofScheme pV z, ⟨z, hz, rfl⟩⟩
  obtain ⟨y, hyImage, hyA⟩ :=
    ((@dense_iff_inter_open _ (dmFiniteTypeProperStacks.pointsTopology X) A).mp
      hADense) _ hImageOpen hImageNonempty
  obtain ⟨z, hzO, hzImage⟩ := hyImage
  have hfz : fPts (qV z) = StackPoints.ofScheme pV z := by
    change fPts (dmFiniteTypeProperStacks.pointOfScheme (schemeStack V) V idMap z) = _
    rw [hfPtsEq V idMap z]
    exact (StackPoints.ofScheme_precomp pV (𝟙 V) z).trans (by simp)
  exact ⟨qV z, hzO, by change fPts (qV z) ∈ A; rw [hfz, hzImage]; exact hyA⟩

private lemma genericPoint_mem_open {α : Type*} [TopologicalSpace α] {η : α}
    (hη : IsGenericPoint η Set.univ) {O : Set α} (hO : IsOpen O) (hne : O.Nonempty) : η ∈ O := by
  by_contra hnot
  have hsub : closure ({η} : Set α) ⊆ Oᶜ :=
    closure_minimal (Set.singleton_subset_iff.mpr hnot) hO.isClosed_compl
  rw [hη.def] at hsub
  obtain ⟨x, hx⟩ := hne
  exact hsub (Set.mem_univ x) hx

private noncomputable def mkCompChartData
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M)
    (hs : s ≠ zeroRationalSection a.source.X M)
    (V : Scheme.{u}) (pV : StackInGroupoids.Hom (schemeStack V) a.source.X)
    (hpV : IsRepresentableWith (HoldsViaSome @Etale) pV)
    (hInt : IsIntegral V) (hNoeth : IsLocallyNoetherian V)
    (u0 : V)
    (hGen : ∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) a.sourceWhole.W.toStack) (x : T),
      @IsGenericPoint (dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme a.sourceWhole.W.toStack T t x) Set.univ ∧
      dmFiniteTypeProperStacks.pointOfScheme a.source.X V pV u0 =
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp t
            (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left) x) :
    sectionOrderChartData Y W a M s hs a.sourceWhole :=
  let fPtsSpec := HodgeAtoms.Stack.points_map_continuous_existsUnique pV
  let ce : sectionOrderChartEtale Y W a a.sourceWhole :=
    { U := V
      p := pV
      hp := hpV
      hSchemeDM := HodgeAtoms.Stack.schemeStack_isDeligneMumford V
      fPts := fPtsSpec.choose
      hfPts := fPtsSpec.choose_spec.1.1
      hfPtsEq := fPtsSpec.choose_spec.1.2
      hPullDense := etaleChart_pullDense pV hpV fPtsSpec.choose fPtsSpec.choose_spec.1.2
      hIntegral := hInt
      hLocallyNoetherian := hNoeth
      u := u0
      hGeneric := hGen }
  let ct := Classical.choice (sectionOrderChartTrivialization_exists Y W a M s hs a.sourceWhole ce)
  let cp := Classical.choice (sectionOrderChartPulled_exists Y W a M s hs a.sourceWhole ce ct)
  { etale := ce, triv := ct, pulledData := cp }

private noncomputable def retargetChartData
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M)
    (hs : s ≠ zeroRationalSection a.source.X M)
    {D₀ D : IntegralClosedSubstack a.source}
    (cd : sectionOrderChartData Y W a M s hs D₀)
    (x : cd.etale.U)
    (hGen : ∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) D.W.toStack) (z : T),
      @IsGenericPoint (dmFiniteTypeProperStacks.points D.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology D.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme D.W.toStack T t z) Set.univ ∧
      dmFiniteTypeProperStacks.pointOfScheme a.source.X cd.etale.U cd.etale.p x =
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp t
            (ClosedSubstack.inclusionOver a.source D.W).left) z) :
    sectionOrderChartData Y W a M s hs D :=
  let ceD : sectionOrderChartEtale Y W a D :=
    { U := cd.etale.U
      p := cd.etale.p
      hp := cd.etale.hp
      hSchemeDM := cd.etale.hSchemeDM
      fPts := cd.etale.fPts
      hfPts := cd.etale.hfPts
      hfPtsEq := cd.etale.hfPtsEq
      hPullDense := cd.etale.hPullDense
      hIntegral := cd.etale.hIntegral
      hLocallyNoetherian := cd.etale.hLocallyNoetherian
      u := x
      hGeneric := hGen }
  let ctD : sectionOrderChartTrivialization Y W a M s hs D ceD :=
    { Mchart := cd.triv.Mchart
      hMchart := cd.triv.hMchart
      hInvertible := cd.triv.hInvertible
      O := cd.triv.O
      e := cd.triv.e
      hDense := cd.triv.hDense
      sRep := cd.triv.sRep
      sRep_eq := cd.triv.sRep_eq
      hChartMem := cd.triv.hChartMem
      hGenerator := cd.triv.hGenerator }
  let cpD : sectionOrderChartPulled Y W a M s hs D ceD ctD :=
    Classical.choice (sectionOrderChartPulled_exists Y W a M s hs D ceD ctD)
  { etale := ceD, triv := ctD, pulledData := cpD }

/-- A finite family of chart schemes and maps carries the scheme divisors of the pulled
section. For each integral closed substack, a separate point and section-order chart datum use
one of those fixed schemes and maps. The base chart data supply the divisors; their point
fields are not required to serve as the chosen points for all substacks. -/
@[blueprint "def.first_chern_operation_dm_stacks.section_order_finite_support_child2_charts"]
theorem sectionOrderFiniteSupport_child2_charts
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M)
    (hs : s ≠ zeroRationalSection a.source.X M)
    (U0 : Scheme.{u}) (p0 : StackInGroupoids.Hom (schemeStack U0) a.source.X)
    (hEt0 : IsRepresentableWith (HoldsViaSome @Etale) p0)
    (hSurj0 : IsRepresentableWith (HoldsViaSome @Surjective) p0)
    (hNoeth0 : IsNoetherian U0) :
    ∃ (n : ℕ)
      (c₀ : Fin n → sectionOrderChartData Y W a M s hs a.sourceWhole)
      (hC : ∀ j, CompactSpace (c₀ j).etale.U),
      letI : ∀ j, IsIntegral (c₀ j).etale.U := fun j => (c₀ j).etale.hIntegral
      letI : ∀ j, IsLocallyNoetherian (c₀ j).etale.U := fun j => (c₀ j).etale.hLocallyNoetherian
      ∃ (d : ∀ j, AlgebraicCycle (c₀ j).etale.U ℤ),
        (∀ j, d j =
          letI : IsIntegral (c₀ j).etale.U := (c₀ j).etale.hIntegral
          letI : IsLocallyNoetherian (c₀ j).etale.U := (c₀ j).etale.hLocallyNoetherian
          letI : SheafOfModules.isInvertible (c₀ j).etale.U (c₀ j).triv.Mchart := (c₀ j).triv.hInvertible
          HodgeAtoms.Chow.rationalSectionDivisor (c₀ j).triv.Mchart (c₀ j).triv.e
            (c₀ j).triv.hDense) ∧
        ∃ (c : ∀ D : IntegralClosedSubstack a.source,
            sectionOrderChartData Y W a M s hs D)
          (ξ : ∀ D : IntegralClosedSubstack a.source, Σ j, (c₀ j).etale.U)
          (hU : ∀ D, (c D).etale.U = (c₀ (ξ D).1).etale.U)
          (hP : ∀ D, hU D ▸ (c D).etale.p = (c₀ (ξ D).1).etale.p)
          (hX : ∀ D, hU D ▸ (c D).etale.u = (ξ D).2)
          (hPoint : ∀ D,
            dmFiniteTypeProperStacks.pointOfScheme a.source.X (c D).etale.U (c D).etale.p (c D).etale.u =
              dmFiniteTypeProperStacks.pointOfScheme a.source.X (c₀ (ξ D).1).etale.U
                (c₀ (ξ D).1).etale.p (ξ D).2),
          ∀ D : IntegralClosedSubstack a.source,
            sectionOrder Y W a M s hs D = d (ξ D).1 (ξ D).2 := by
  classical
  have : IsNoetherian U0 := hNoeth0
  have hNormal0 : IsNormalScheme U0 := a.normal U0 p0 hEt0 hSurj0
  have hnormal : ∀ x : U0,
      IsDomain (U0.presheaf.stalk x) ∧ IsIntegrallyClosed (U0.presheaf.stalk x) := fun _ =>
    ⟨inferInstance, inferInstance⟩
  have hReducedU0 : IsReduced U0 :=
    isReduced_of_isReduced_stalk U0
  have etaleToSmooth : ∀ {X : StackInGroupoids.{u}} {T : Scheme.{u}}
      (q : StackInGroupoids.Hom (schemeStack T) X),
      IsRepresentableWith (HoldsViaSome @Etale) q →
      IsRepresentableWith (HoldsViaSome @Smooth) q := by
    intro X T q hq
    refine ⟨hq.1, hq.2.1, fun T' t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hq.2.2 T' t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  let atlas0 : SmoothAtlas a.source.X.toSchPseudofunctor :=
    { U := U0
      map := p0
      isSmooth := etaleToSmooth p0 hEt0
      isSurjective := hSurj0 }
  have hAtlas0Surj : Function.Surjective
      (fun x : U0 => dmFiniteTypeProperStacks.pointOfScheme a.source.X U0 p0 x) :=
    (points_atlas_and_space_agreement.2 atlas0).2.2
  have hFinComp : (irreducibleComponents U0).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let eComp : Fin hFinComp.toFinset.card ≃ {C : Set U0 // C ∈ irreducibleComponents U0} :=
    hFinComp.toFinset.equivFin.symm.trans (Equiv.subtypeEquivRight fun _ => hFinComp.mem_toFinset)
  let n : ℕ := hFinComp.toFinset.card
  let C : Fin n → Set U0 := fun j => (eComp j).1
  have hCmem : ∀ j, C j ∈ irreducibleComponents U0 := fun j => (eComp j).2
  have hCprop : ∀ j, IsOpen (C j) ∧
      IsIntegral (Scheme.IdealSheafData.vanishingIdeal
        ⟨C j, isClosed_of_mem_irreducibleComponents (C j) (hCmem j)⟩).subscheme := fun j =>
    let h := irreducible_component_open_integral U0 hnormal (C j) (hCmem j)
    ⟨h.1, h.2.1⟩
  let I : Fin n → U0.IdealSheafData := fun j =>
    Scheme.IdealSheafData.vanishingIdeal
      ⟨C j, isClosed_of_mem_irreducibleComponents (C j) (hCmem j)⟩
  let V : Fin n → Scheme.{u} := fun j => (I j).subscheme
  let ι : ∀ j, V j ⟶ U0 := fun j => (I j).subschemeι
  have hRangeι : ∀ j, Set.range (ι j) = C j := fun j => by
    change Set.range (I j).subschemeι = C j
    rw [Scheme.IdealSheafData.range_subschemeι]
    rfl
  have hιOpen : ∀ j, IsOpenImmersion (ι j) := fun j =>
    Hironaka.Resolution.isOpenImmersion_of_isClosedImmersion_of_isOpen_range (ι j)
      ((hRangeι j).symm ▸ (hCprop j).1)
  have hCompactV : ∀ j, CompactSpace (V j) := fun j => by
    have hClosedEmb : Topology.IsClosedEmbedding (ι j) := (ι j).isClosedEmbedding
    have hCompImg : IsCompact (ι j '' Set.univ) := by
      rw [Set.image_univ, hRangeι j]
      exact (isClosed_of_mem_irreducibleComponents (C j) (hCmem j)).isCompact
    exact isCompact_univ_iff.mp (hClosedEmb.isCompact_iff.mpr hCompImg)
  let pV : ∀ j, StackInGroupoids.Hom (schemeStack (V j)) a.source.X := fun j =>
    Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ι j))) p0
  have hpV : ∀ j, IsRepresentableWith (HoldsViaSome @Etale) (pV j) := fun j => by
    have := hιOpen j
    exact HodgeAtoms.Stack.compositionRepresentableEtale _ p0
      (HodgeAtoms.Stack.schemeMap_isRepresentableWith (ι j) inferInstance) hEt0
  have hLocNoethV : ∀ j, IsLocallyNoetherian (V j) := fun j => by
    let fV : V j ⟶ B := a.source.str (((pV j).app (.mk (Opposite.op (V j)))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (V j ⟶ V j)) from ⟨⟨𝟙 (V j)⟩⟩))
    have : LocallyOfFiniteType fV :=
      chart_locallyOfFiniteType a.source a.sourceWhole.isFiniteType (V j) (pV j) (hpV j)
    exact LocallyOfFiniteType.isLocallyNoetherian fV
  -- Generic point of `a.sourceWhole` maps to a generic point of `|a.source.X|`.
  obtain ⟨U_S, p_S, hS_et, hS_surj⟩ := a.sourceWhole.etaleAtlas_exists
  let atlasS : SmoothAtlas a.sourceWhole.W.toStack.toSchPseudofunctor :=
    { U := U_S, map := p_S, isSmooth := etaleToSmooth p_S hS_et, isSurjective := hS_surj }
  have hAtlasSSurj : Function.Surjective
      (fun x : U_S => dmFiniteTypeProperStacks.pointOfScheme a.sourceWhole.W.toStack U_S p_S x) :=
    (points_atlas_and_space_agreement.2 atlasS).2.2
  obtain ⟨η_S, hη_S⟩ := HodgeAtoms.Stack.integral_points_generic a.sourceWhole
  obtain ⟨u_S, hu_S⟩ := hAtlasSSurj η_S
  let inclS : StackInGroupoids.Hom a.sourceWhole.W.toStack a.source.X :=
    (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left
  obtain ⟨fS, hfS_cont, hfS_field⟩ := HodgeAtoms.Stack.stackPoints_map_continuous inclS
  have hfS_eq : fS (dmFiniteTypeProperStacks.pointOfScheme a.sourceWhole.W.toStack U_S p_S u_S) =
      dmFiniteTypeProperStacks.pointOfScheme a.source.X U_S
        (Pseudofunctor.StrongTrans.vcomp p_S inclS) u_S := by
    let fp : StackFieldPoint a.sourceWhole.W.toStack.toSchPseudofunctor :=
      { S := Spec (U_S.residueField u_S)
        isSpecOfField := ⟨U_S.residueField u_S, Field.toIsField _, ⟨Iso.refl _⟩⟩
        x := (a.sourceWhole.W.toStack.toSchPseudofunctor.map (U_S.fromSpecResidueField u_S).op.toLoc).toFunctor.obj
          ((p_S.app ⟨op U_S⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (U_S ⟶ U_S)) from ⟨⟨𝟙 U_S⟩⟩)) }
    have h1 := hfS_field fp
    change fS (dmFiniteTypeProperStacks.pointOfScheme a.sourceWhole.W.toStack U_S p_S u_S) = _ at h1
    rw [h1]
    refine Quot.sound ⟨Spec (U_S.residueField u_S),
      ⟨U_S.residueField u_S, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (a.source.X.toSchPseudofunctor.mapId
        (.mk (op (Spec (U_S.residueField u_S)))))).app _ ≪≫
      (Cat.Hom.toNatIso (inclS.naturality (U_S.fromSpecResidueField u_S).op.toLoc)).app _ ≪≫
      ((Cat.Hom.toNatIso (a.source.X.toSchPseudofunctor.mapId
        (.mk (op (Spec (U_S.residueField u_S)))))).app _).symm
  have hfS_surj : Function.Surjective fS := by
    intro y
    obtain ⟨⟨S, hS, x⟩, rfl⟩ := Quot.exists_rep y
    have hmem : a.sourceWhole.W.objects.prop (.mk (Opposite.op S)) x := by
      have h1 : a.sourceWhole.W.objects.prop = ⊤ := a.source_is_whole
      simp [h1]
    let x' : a.sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (Opposite.op S)) := ⟨x, hmem⟩
    exact ⟨Quot.mk _ ⟨S, hS, x'⟩, hfS_field { S := S, isSpecOfField := hS, x := x' }⟩
  have hGenS : @IsGenericPoint (dmFiniteTypeProperStacks.points a.source.X)
      (dmFiniteTypeProperStacks.pointsTopology a.source.X) (fS η_S) Set.univ := by
    let : TopologicalSpace (dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack
    let : TopologicalSpace (dmFiniteTypeProperStacks.points a.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology a.source.X
    rw [IsGenericPoint, Set.eq_univ_iff_forall]
    intro y
    obtain ⟨w, rfl⟩ := hfS_surj y
    have hw : w ∈ closure ({η_S} : Set _) := by
      rw [hη_S.def]; exact Set.mem_univ w
    have hsub := image_closure_subset_closure_image hfS_cont (s := ({η_S} : Set _))
    rw [Set.image_singleton] at hsub
    exact hsub ⟨w, hw, rfl⟩
  have hGenPoint : ∀ j : Fin n,
      ∃ u0 : V j,
        dmFiniteTypeProperStacks.pointOfScheme a.source.X (V j) (pV j) u0 =
          dmFiniteTypeProperStacks.pointOfScheme a.source.X U_S
            (Pseudofunctor.StrongTrans.vcomp p_S inclS) u_S := by
    intro j
    have hpV_flat : IsRepresentableWith
        (HoldsViaSome (fun {T₁ T₂ : Scheme.{u}} (f : T₁ ⟶ T₂) =>
          Flat f ∧ LocallyOfFinitePresentation f)) (pV j) := by
      refine ⟨(hpV j).1, (hpV j).2.1, fun T t => ?_⟩
      obtain ⟨R, π, hπ⟩ := (hpV j).2.2 T t
      have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
      exact ⟨R, π, inferInstance, inferInstance⟩
    have hOpenMap : IsOpenMap (StackPoints.ofScheme (pV j)) :=
      HodgeAtoms.Stack.etaleAtlas_isOpenMap (pV j) hpV_flat
    have hVne : Nonempty (V j) := let := (hCprop j).2; inferInstance
    let O : Set (dmFiniteTypeProperStacks.points a.source.X) :=
      StackPoints.ofScheme (pV j) '' Set.univ
    have hOOpen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) O :=
      hOpenMap _ isOpen_univ
    have hONe : O.Nonempty := ⟨_, ⟨Classical.choice hVne, Set.mem_univ _, rfl⟩⟩
    have hmem : fS η_S ∈ O :=
      @genericPoint_mem_open _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) _ hGenS O hOOpen hONe
    obtain ⟨u0, _, hu0⟩ := hmem
    refine ⟨u0, ?_⟩
    change StackPoints.ofScheme (pV j) u0 = _
    rw [hu0, ← hu_S, hfS_eq]
  let c₀ : Fin n → sectionOrderChartData Y W a M s hs a.sourceWhole := fun j =>
    mkCompChartData Y W a M s hs (V j) (pV j) (hpV j) (hCprop j).2 (hLocNoethV j)
      (hGenPoint j).choose ⟨U_S, p_S, u_S, by simpa only [← hu_S] using hη_S, (hGenPoint j).choose_spec⟩
  have hC : ∀ j, CompactSpace (c₀ j).etale.U := hCompactV
  let : ∀ j, IsIntegral (c₀ j).etale.U := fun j => (c₀ j).etale.hIntegral
  let : ∀ j, IsLocallyNoetherian (c₀ j).etale.U := fun j => (c₀ j).etale.hLocallyNoetherian
  let d : ∀ j, AlgebraicCycle (c₀ j).etale.U ℤ := fun j =>
    let : SheafOfModules.isInvertible (c₀ j).etale.U (c₀ j).triv.Mchart := (c₀ j).triv.hInvertible
    HodgeAtoms.Chow.rationalSectionDivisor (c₀ j).triv.Mchart (c₀ j).triv.e (c₀ j).triv.hDense
  -- For each `D : IntegralClosedSubstack a.source`, lift its generic point into some `V j`.
  have hLiftD : ∀ D : IntegralClosedSubstack a.source,
      ∃ (j : Fin n) (x : V j),
        ∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) D.W.toStack) (z : T),
          @IsGenericPoint (dmFiniteTypeProperStacks.points D.W.toStack)
            (dmFiniteTypeProperStacks.pointsTopology D.W.toStack)
            (dmFiniteTypeProperStacks.pointOfScheme D.W.toStack T t z) Set.univ ∧
          dmFiniteTypeProperStacks.pointOfScheme a.source.X (V j) (pV j) x =
            dmFiniteTypeProperStacks.pointOfScheme a.source.X T
              (Pseudofunctor.StrongTrans.vcomp t
                (ClosedSubstack.inclusionOver a.source D.W).left) z := by
    intro D
    obtain ⟨U_D, p_D, hD_et, hD_surj⟩ := D.etaleAtlas_exists
    let atlasD : SmoothAtlas D.W.toStack.toSchPseudofunctor :=
      { U := U_D, map := p_D, isSmooth := etaleToSmooth p_D hD_et, isSurjective := hD_surj }
    have hAtlasDSurj : Function.Surjective
        (fun x : U_D => dmFiniteTypeProperStacks.pointOfScheme D.W.toStack U_D p_D x) :=
      (points_atlas_and_space_agreement.2 atlasD).2.2
    obtain ⟨η, hη⟩ := HodgeAtoms.Stack.integral_points_generic D
    obtain ⟨u_D, hu_D⟩ := hAtlasDSurj η
    obtain ⟨u, hu⟩ := hAtlas0Surj
      (dmFiniteTypeProperStacks.pointOfScheme a.source.X U_D
        (Pseudofunctor.StrongTrans.vcomp p_D
          (ClosedSubstack.inclusionOver a.source D.W).left) u_D)
    let j := eComp.symm ⟨irreducibleComponent u, irreducibleComponent_mem_irreducibleComponents u⟩
    have hjC : C j = irreducibleComponent u := by
      simp [C, j]
    have huRange : u ∈ Set.range (ι j) := by
      rw [hRangeι j, hjC]; exact mem_irreducibleComponent
    obtain ⟨xV, hxV⟩ := huRange
    refine ⟨j, xV, U_D, p_D, u_D, by simpa only [← hu_D] using hη, ?_⟩
    calc
      dmFiniteTypeProperStacks.pointOfScheme a.source.X (V j) (pV j) xV =
          dmFiniteTypeProperStacks.pointOfScheme a.source.X U0 p0 (ι j xV) :=
        StackPoints.ofScheme_precomp p0 (ι j) xV
      _ = dmFiniteTypeProperStacks.pointOfScheme a.source.X U0 p0 u := by rw [hxV]
      _ = _ := hu
  let ξ : ∀ D : IntegralClosedSubstack a.source, Σ j, (c₀ j).etale.U :=
    fun D => ⟨(hLiftD D).choose, (hLiftD D).choose_spec.choose⟩
  let c : ∀ D : IntegralClosedSubstack a.source, sectionOrderChartData Y W a M s hs D := fun D =>
    retargetChartData Y W a M s hs (c₀ (ξ D).1) (ξ D).2 (hLiftD D).choose_spec.choose_spec
  refine ⟨n, c₀, hC, d, fun _ => rfl, c, ξ, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  intro D
  let : IsIntegral (c D).etale.U := (c D).etale.hIntegral
  let : IsLocallyNoetherian (c D).etale.U := (c D).etale.hLocallyNoetherian
  let : SheafOfModules.isInvertible (c D).etale.U (c D).triv.Mchart := (c D).triv.hInvertible
  exact sectionOrderFiniteSupport_child2 Y W a M s hs D (c D)

end HodgeAtoms.Stack.IntegralSubstack
