module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.zero_rational_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_etale_chart_public.sectionOrderChartEtale
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.exists_unit_eq_chart_ratio.etale_site_cover_and_factor
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_points_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence

public noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces AlgebraicGeometry.Scheme.Modules
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma sheaf_map_singleton_injective {X : StackInGroupoids.{u}}
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    {A B : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (α : A ⟶ B)
    (hcov : Presieve.singleton α ∈ etalePrecoverage X.toSchPseudofunctor B)
    {x : M.val.obj (op B)} (hx : M.val.map α.op x = 0) : x = 0 := by
  let S_pf := X.toSchPseudofunctor
  have hM_type : Presieve.IsSheaf (etaleTopology S_pf) (M.val.presheaf ⋙ forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type (etaleTopology S_pf) (M.val.presheaf ⋙ forget AddCommGrpCat)).mp
      ((Presheaf.isSheaf_iff_isSheaf_forget (etaleTopology S_pf) M.val.presheaf
        (forget AddCommGrpCat)).mp M.isSheaf)
  have hM_sieve := hM_type (Sieve.generate (Presieve.singleton α))
    (Precoverage.generate_mem_toGrothendieck hcov)
  have hM_sing := (Presieve.isSheafFor_iff_generate (Presieve.singleton α)).mpr hM_sieve
  have hcompat : ∀ {T : AlgebraicSpaceEtaleObject S_pf} (g₁ g₂ : T ⟶ A),
      g₁ ≫ α = g₂ ≫ α →
      (M.val.presheaf ⋙ forget AddCommGrpCat).map g₁.op (0 : M.val.obj (op A)) =
        (M.val.presheaf ⋙ forget AddCommGrpCat).map g₂.op (0 : M.val.obj (op A)) := by
    intro T g₁ g₂ _
    change M.val.map g₁.op 0 = M.val.map g₂.op 0
    exact (map_zero (M.val.map g₁.op).hom).trans (map_zero (M.val.map g₂.op).hom).symm
  obtain ⟨_, _, hy_uniq⟩ := (Presieve.isSheafFor_singleton.mp hM_sing) (0 : M.val.obj (op A)) hcompat
  exact (hy_uniq x hx).trans (hy_uniq 0 (map_zero (M.val.map α.op).hom)).symm

private lemma points_irreducible_of_whole {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W) :
    @IrreducibleSpace (dmFiniteTypeProperStacks.points a.source.X)
      (dmFiniteTypeProperStacks.pointsTopology a.source.X) := by
  let inclS : StackInGroupoids.Hom a.sourceWhole.W.toStack a.source.X :=
    (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left
  obtain ⟨f, hf_cont, hf_field⟩ := HodgeAtoms.Stack.stackPoints_map_continuous inclS
  have hSurj : Function.Surjective f := by
    intro y
    obtain ⟨⟨S, hS, x⟩, rfl⟩ := Quot.exists_rep y
    have hmem : a.sourceWhole.W.objects.prop (.mk (Opposite.op S)) x := by
      have h1 : a.sourceWhole.W.objects.prop = ⊤ := a.source_is_whole
      simp [h1]
    exact ⟨Quot.mk _ ⟨S, hS, ⟨x, hmem⟩⟩, hf_field { S := S, isSpecOfField := hS, x := ⟨x, hmem⟩ }⟩
  have hPre : @IsPreirreducible (dmFiniteTypeProperStacks.points a.source.X)
      (dmFiniteTypeProperStacks.pointsTopology a.source.X) Set.univ := by
    intro U V hU hV hUne hVne
    rw [Set.univ_inter] at hUne hVne
    have hU' : @IsOpen (dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack) (f ⁻¹' U) :=
      @Continuous.isOpen_preimage _ _
        (dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology a.source.X) f hf_cont _ hU
    have hV' : @IsOpen (dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack) (f ⁻¹' V) :=
      @Continuous.isOpen_preimage _ _
        (dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology a.source.X) f hf_cont _ hV
    have hUne' : (f ⁻¹' U).Nonempty := by
      obtain ⟨u, hu⟩ := hUne; obtain ⟨w, rfl⟩ := hSurj u; exact ⟨w, hu⟩
    have hVne' : (f ⁻¹' V).Nonempty := by
      obtain ⟨v, hv⟩ := hVne; obtain ⟨w, rfl⟩ := hSurj v; exact ⟨w, hv⟩
    have hw := a.sourceWhole.irreducible.toPreirreducibleSpace.isPreirreducible_univ
      (f ⁻¹' U) (f ⁻¹' V) hU' hV' (by simpa using hUne') (by simpa using hVne')
    obtain ⟨w, hw⟩ := hw
    exact ⟨f w, by simp at hw ⊢; exact ⟨hw.1, hw.2⟩⟩
  obtain ⟨w0⟩ := a.sourceWhole.irreducible.toNonempty
  let : TopologicalSpace (dmFiniteTypeProperStacks.points a.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology a.source.X
  exact @IrreducibleSpace.mk _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) ⟨hPre⟩ ⟨f w0⟩

@[blueprint "section_order_chart_data_trivialization_section"]
theorem sectionOrderChartTrivializationSection_exists
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M)
    (hs : s ≠ zeroRationalSection a.source.X M)
    (D : IntegralClosedSubstack a.source)
    (c : sectionOrderChartEtale Y W a D)
    (Mchart : c.U.Modules)
    (hMchart : uliftModulePresheaf.{u + 1} _ Mchart.val ≅
      ((zariskiRestriction a.source.X.toSchPseudofunctor c.U c.p c.hp).obj M).val)
    [hInvertible : SheafOfModules.isInvertible c.U Mchart] :
    ∃ (O : c.U.Opens) (hDense : Dense (O : Set c.U))
      (sRep : rationalSectionRepresentative a.source.X M)
      (sRep_eq : rationalSection.mk sRep = s)
      (hChartMem :
        let V := zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp O
        ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
          dmFiniteTypeProperStacks.pointOfScheme a.source.X T
            (Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) t ∈
            sRep.1.1)
      (sChart : Γ(Mchart, O))
      (hChart : hMchart.hom.app (op O) (ULift.up sChart) =
        sRep.2.1 (op ⟨
          zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp O,
          hChartMem⟩)),
      O ≤ Mchart.nonvanishingLocus sChart := by
  classical
  have : IsIntegral c.U := c.hIntegral
  have : IsLocallyNoetherian c.U := c.hLocallyNoetherian
  refine rationalSection.inductionOn (motive := fun s' => s' ≠ zeroRationalSection a.source.X M →
    ∃ (O : c.U.Opens) (hDense : Dense (O : Set c.U))
      (sRep : rationalSectionRepresentative a.source.X M)
      (sRep_eq : rationalSection.mk sRep = s')
      (hChartMem :
        let V := zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp O
        ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
          dmFiniteTypeProperStacks.pointOfScheme a.source.X T
            (Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) t ∈
            sRep.1.1)
      (sChart : Γ(Mchart, O))
      (hChart : hMchart.hom.app (op O) (ULift.up sChart) =
        sRep.2.1 (op ⟨
          zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp O,
          hChartMem⟩)),
      O ≤ Mchart.nonvanishingLocus sChart) s (fun sRep hs => ?_) hs
  have hsRep_eq : rationalSection.mk sRep = rationalSection.mk sRep := rfl
  let P_rep : ObjectProperty (AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor) :=
    fun V => ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme a.source.X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) t ∈ sRep.1.1
  -- Continuous map `qU : c.U → |schemeStack c.U|` with `c.fPts (qU x) = StackPoints.ofScheme c.p x`.
  let idMap : StackInGroupoids.Hom (schemeStack c.U) (schemeStack c.U) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 c.U))
  let atlasU : SmoothAtlas (schemeStack c.U).toSchPseudofunctor :=
    { U := c.U
      map := idMap
      isSmooth := HodgeAtoms.Stack.schemeMap_isRepresentableWith (𝟙 c.U) inferInstance
      isSurjective := HodgeAtoms.Stack.schemeMap_isRepresentableWith (𝟙 c.U) inferInstance }
  let qU : c.U → dmFiniteTypeProperStacks.points (schemeStack c.U) :=
    dmFiniteTypeProperStacks.pointOfScheme (schemeStack c.U) c.U idMap
  have hAtlasU := points_atlas_and_space_agreement.2 atlasU
  have hfq : ∀ x : c.U, c.fPts (qU x) = StackPoints.ofScheme c.p x := fun x => by
    change c.fPts (dmFiniteTypeProperStacks.pointOfScheme (schemeStack c.U) c.U idMap x) = _
    rw [c.hfPtsEq c.U idMap x]
    exact (StackPoints.ofScheme_precomp c.p (𝟙 c.U) x).trans (by simp)
  have hOfScheme_cont : @Continuous _ _ inferInstance
      (dmFiniteTypeProperStacks.pointsTopology a.source.X) (StackPoints.ofScheme c.p) := by
    let : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack c.U)) :=
      dmFiniteTypeProperStacks.pointsTopology (schemeStack c.U)
    let : TopologicalSpace (dmFiniteTypeProperStacks.points a.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology a.source.X
    have hcomp : StackPoints.ofScheme c.p = c.fPts ∘ qU := funext fun x => (hfq x).symm
    rw [hcomp]
    exact c.hfPts.comp hAtlasU.1
  let V₀ : c.U.Opens := ⟨(StackPoints.ofScheme c.p) ⁻¹' sRep.1.1,
    @Continuous.isOpen_preimage _ _ inferInstance
      (dmFiniteTypeProperStacks.pointsTopology a.source.X) _ hOfScheme_cont sRep.1.1 sRep.1.2.1⟩
  have hV₀_ne : (V₀ : Set c.U).Nonempty := by
    let : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack c.U)) :=
      dmFiniteTypeProperStacks.pointsTopology (schemeStack c.U)
    have hDensePre := c.hPullDense sRep.1.1 sRep.1.2.1 sRep.1.2.2
    have : Nonempty (dmFiniteTypeProperStacks.points (schemeStack c.U)) :=
      ⟨qU (Classical.choice (inferInstance : Nonempty c.U))⟩
    obtain ⟨y, hy⟩ := hDensePre.nonempty
    obtain ⟨x, hx⟩ := hAtlasU.2.2 y
    refine ⟨x, ?_⟩
    change StackPoints.ofScheme c.p x ∈ sRep.1.1
    rw [← hfq x, show qU x = y from hx]
    exact hy
  have hChartMemOfLe : ∀ (O : c.U.Opens) (_ : O ≤ V₀),
      P_rep (zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp O) := by
    intro O hOV T g t
    let g' : T ⟶ O.toScheme := yoneda.preimage g.hom
    have hg'_eq : yoneda.map g' = g.hom := yoneda.map_preimage _
    have hpt : dmFiniteTypeProperStacks.pointOfScheme a.source.X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)
          (zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp O).v) t =
        StackPoints.ofScheme c.p (O.ι (g' t)) := by
      have h1 : Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)
          (zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp O).v =
          Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g'))
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map O.ι)) c.p) := by
        rw [hg'_eq]; rfl
      have h2 := congrArg (fun f => dmFiniteTypeProperStacks.pointOfScheme a.source.X T f t) h1
      have h3 : StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g'))
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map O.ι)) c.p)) t =
          StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map O.ι)) c.p) (g' t) :=
        StackPoints.ofScheme_precomp _ g' t
      have h4 : StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map O.ι)) c.p) (g' t) =
          StackPoints.ofScheme c.p (O.ι (g' t)) :=
        StackPoints.ofScheme_precomp c.p O.ι (g' t)
      exact h2.trans (h3.trans h4)
    rw [hpt]
    exact hOV (g' t).2
  let V₀_et := zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp V₀
  let s₀_et : M.val.obj (op V₀_et) := sRep.2.1 (op ⟨V₀_et, hChartMemOfLe V₀ le_rfl⟩)
  let s₀ : Γ(Mchart, V₀) := (hMchart.inv.app (op V₀) s₀_et).down
  have hs₀_eq : hMchart.hom.app (op V₀) (ULift.up s₀) = s₀_et := by
    have h := congr($(hMchart.inv_hom_id).app (op V₀) s₀_et)
    exact h
  -- Show `s₀ ≠ 0`; otherwise `sRep` vanishes on the nonempty open image of `V₀`, hence `s = 0`.
  have hs₀_ne : s₀ ≠ 0 := by
    intro hs₀_zero
    have hs₀_et_zero : s₀_et = 0 := by
      rw [← hs₀_eq, hs₀_zero]
      exact map_zero (hMchart.hom.app (op V₀)).hom
    let pV₀ : StackInGroupoids.Hom (schemeStack V₀.toScheme) a.source.X := V₀_et.v
    have hpV₀ : IsRepresentableWith (HoldsViaSome @Etale) pV₀ := V₀_et.isEtale
    have hpV₀_flat : IsRepresentableWith
        (HoldsViaSome (fun {T₁ T₂ : Scheme.{u}} (f : T₁ ⟶ T₂) =>
          Flat f ∧ LocallyOfFinitePresentation f)) pV₀ := by
      refine ⟨hpV₀.1, hpV₀.2.1, fun T t => ?_⟩
      obtain ⟨R, π, hπ⟩ := hpV₀.2.2 T t
      have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
      exact ⟨R, π, inferInstance, inferInstance⟩
    have hOpenV₀ : IsOpenMap (StackPoints.ofScheme pV₀) :=
      HodgeAtoms.Stack.etaleAtlas_isOpenMap pV₀ hpV₀_flat
    let Bset : Set (dmFiniteTypeProperStacks.points a.source.X) :=
      StackPoints.ofScheme pV₀ '' Set.univ
    have hBOpen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) Bset :=
      hOpenV₀ _ isOpen_univ
    have hBNe : Bset.Nonempty := by
      obtain ⟨x, hx⟩ := hV₀_ne
      exact ⟨StackPoints.ofScheme pV₀ ⟨x, hx⟩, ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩⟩
    have hIrred := points_irreducible_of_whole Y W a
    have hBDense : @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) Bset := by
      let : TopologicalSpace (dmFiniteTypeProperStacks.points a.source.X) :=
        dmFiniteTypeProperStacks.pointsTopology a.source.X
      have : PreirreducibleSpace (dmFiniteTypeProperStacks.points a.source.X) :=
        hIrred.toPreirreducibleSpace
      exact hBOpen.dense hBNe
    have hBA : Bset ⊆ sRep.1.1 := by
      rintro _ ⟨⟨x, hx⟩, _, rfl⟩
      have h1 : StackPoints.ofScheme pV₀ ⟨x, hx⟩ = StackPoints.ofScheme c.p x :=
        StackPoints.ofScheme_precomp c.p V₀.ι ⟨x, hx⟩
      rw [h1]; exact hx
    have hZero : rationalSection.mk sRep = zeroRationalSection a.source.X M := by
      apply rationalSection.sound
      refine ⟨⟨Bset, hBOpen, hBDense⟩, fun y hy => ⟨hBA hy, Set.mem_univ y⟩, fun Usub => ?_⟩
      let Uet : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor := Usub.unop.1
      have hUetB : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ Uet.V) (t : T),
          dmFiniteTypeProperStacks.pointOfScheme a.source.X T
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) Uet.v) t ∈ Bset :=
        Usub.unop.2
      -- Step 1: Pass from `Uet` to an étale scheme cover `Wsch`.
      obtain ⟨UW, aW, haW⟩ := Uet.V.property.exists_etaleAtlas
      let πW : EtalePresentation Uet.V.obj := ⟨UW, aW, haW⟩
      let tW : StackInGroupoids.Hom (schemeStack UW) a.source.X :=
        (HodgeAtoms.Stack.ofPresheafHom πW.a).vcomp Uet.v
      have htW : IsRepresentableWith (HoldsViaSome @Etale) tW :=
        HodgeAtoms.Stack.compositionRepresentableEtale _ Uet.v
          ((HodgeAtoms.Stack.isEtaleSpaceHom_iff _).1
            (HodgeAtoms.Stack.isEtaleSpaceHom_of_etaleAtlas _ πW.isEtaleAtlas)) Uet.isEtale
      let Wsch : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor :=
        ⟨AlgSpace.ofScheme.obj UW, tW, htW⟩
      let αW : Wsch ⟶ Uet :=
        ⟨ObjectProperty.homMk πW.a,
          @Iso.refl ((ofAlgSpace Wsch.V).toSchPseudofunctor ⟶ a.source.X.toSchPseudofunctor)
            Pseudofunctor.StrongTrans.homCategory tW⟩
      have hαW_cov : Presieve.singleton αW ∈ etalePrecoverage a.source.X.toSchPseudofunctor Uet := by
        refine ⟨fun A g hg => ?_, fun x => ?_⟩
        · cases hg; exact HodgeAtoms.Stack.isEtaleSpaceHom_of_etaleAtlas _ πW.isEtaleAtlas
        · refine ⟨Wsch, αW, Presieve.singleton_self αW, ?_⟩
          obtain ⟨r, hr⟩ := HodgeAtoms.Stack.etaleAtlas_points_surjective πW.a πW.isEtaleAtlas x
          exact ⟨schemePoint UW r, hr⟩
      have hWschB : ∀ w : UW, StackPoints.ofScheme tW w ∈ Set.range (StackPoints.ofScheme pV₀) := fun w => by
        obtain ⟨y, _, hy⟩ := hUetB UW (ObjectProperty.homMk πW.a) w
        exact ⟨y, hy⟩
      have hWschA : P_rep Wsch := by
        intro T g t
        let g' : T ⟶ UW := yoneda.preimage g.hom
        have hg' : yoneda.map g' = g.hom := yoneda.map_preimage _
        have hpt : dmFiniteTypeProperStacks.pointOfScheme a.source.X T
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) tW) t =
            StackPoints.ofScheme tW (g' t) := by
          rw [← hg']; exact StackPoints.ofScheme_precomp tW g' t
        rw [hpt]
        have hw := hWschB (g' t)
        rw [← Set.image_univ] at hw
        exact hBA hw
      -- Step 2: Pull back `pV₀` along `tW` to get a covering `β : ZR ⟶ Wsch` factoring through `V₀_et`.
      obtain ⟨ZR, β, γ, hβ_cov, hZR_pts⟩ := HodgeAtoms.Stack.etale_site_cover_and_factor pV₀ hpV₀ tW htW hWschB
      have hZRA : P_rep ZR := by
        intro T g t
        rw [hZR_pts T g t]
        exact hWschA T (g ≫ β.φ) t
      apply sheaf_map_singleton_injective M αW hαW_cov
      have hnat1 : M.val.map αW.op (sRep.2.1 (op ⟨Uet, fun T g t => hBA (hUetB T g t)⟩)) =
          sRep.2.1 (op ⟨Wsch, hWschA⟩) :=
        sRep.2.2 (show (⟨Wsch, hWschA⟩ : P_rep.FullSubcategory) ⟶
          ⟨Uet, fun T g t => hBA (hUetB T g t)⟩ from ObjectProperty.homMk αW).op
      change M.val.map αW.op (sRep.2.1 (op ⟨Uet, fun T g t => hBA (hUetB T g t)⟩)) = 0
      rw [hnat1]
      apply sheaf_map_singleton_injective M β hβ_cov
      have hnat2 : M.val.map β.op (sRep.2.1 (op ⟨Wsch, hWschA⟩)) =
          sRep.2.1 (op ⟨ZR, hZRA⟩) :=
        sRep.2.2 (show (⟨ZR, hZRA⟩ : P_rep.FullSubcategory) ⟶
          ⟨Wsch, hWschA⟩ from ObjectProperty.homMk β).op
      have hnat3 : M.val.map γ.op s₀_et = sRep.2.1 (op ⟨ZR, hZRA⟩) :=
        sRep.2.2 (show (⟨ZR, hZRA⟩ : P_rep.FullSubcategory) ⟶
          ⟨V₀_et, hChartMemOfLe V₀ le_rfl⟩ from ObjectProperty.homMk γ).op
      rw [hnat2, ← hnat3, hs₀_et_zero]
      exact map_zero (M.val.map γ.op).hom
    exact hs (hsRep_eq.symm.trans hZero)
  -- Now `s₀ ≠ 0` on the reduced irreducible scheme `c.U`, so `O := Mchart.nonvanishingLocus s₀` is dense.
  let O : c.U.Opens := Mchart.nonvanishingLocus s₀
  have hOV₀ : O ≤ V₀ := Mchart.nonvanishingLocus_le s₀
  have hO_ne_bot : O ≠ ⊥ := by
    intro hbot
    exact hs₀_ne ((Mchart.nonvanishingLocus_eq_bot_iff s₀).mp hbot)
  have hO_ne : (O : Set c.U).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hO_ne_bot (TopologicalSpace.Opens.ext hempty)
  have hDense : Dense (O : Set c.U) := O.isOpen.dense hO_ne
  let iOV₀ : O ⟶ V₀ := homOfLE hOV₀
  let sChart : Γ(Mchart, O) := Mchart.val.map iOV₀.op s₀
  have hNonvanishing : O ≤ Mchart.nonvanishingLocus sChart := by
    change O ≤ Mchart.nonvanishingLocus (Mchart.presheaf.map iOV₀.op s₀)
    rw [Mchart.nonvanishingLocus_map iOV₀ s₀, inf_idem]
  have hChart : hMchart.hom.app (op O) (ULift.up sChart) =
      sRep.2.1 (op ⟨zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp O,
        hChartMemOfLe O hOV₀⟩) := by
    have hnatM := congr($(hMchart.hom.naturality iOV₀.op) (ULift.up s₀))
    change hMchart.hom.app (op O) (ULift.up sChart) =
      ((zariskiRestriction a.source.X.toSchPseudofunctor c.U c.p c.hp).obj M).val.map iOV₀.op
        (hMchart.hom.app (op V₀) (ULift.up s₀)) at hnatM
    rw [hnatM, hs₀_eq]
    exact sRep.2.2 (show (⟨zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp O,
        hChartMemOfLe O hOV₀⟩ : P_rep.FullSubcategory) ⟶
      ⟨V₀_et, hChartMemOfLe V₀ le_rfl⟩ from
        ObjectProperty.homMk ((zariskiRestrictionSiteFunctor a.source.X.toSchPseudofunctor c.U c.p c.hp).map iOV₀)).op
  exact ⟨O, hDense, sRep, hsRep_eq, hChartMemOfLe O hOV₀, sChart, hChart, hNonvanishing⟩

end HodgeAtoms.Stack.IntegralSubstack
