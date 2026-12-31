module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.exists_unit_eq_chart_ratio.etale_site_cover_and_factor
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.exists_unit_eq_chart_ratio.exists_trivialized_integral_chart
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_has_isos
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_has_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction

public section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- On the chosen dense open, scalar multiplication on the second section is injective. -/
theorem exists_unit_ratio_rep_cancel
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
    ∃ r : rationalSectionRepresentative a.source.X
        (SheafOfModules.unit (structureSheaf a.source.X.toSchPseudofunctor)),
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
          x • (show M.val.obj (op Z.1) from r₂.sectionData.val (op ⟨Z.1, hZ₂⟩)))) := by
  classical
  let S_pf := a.source.X.toSchPseudofunctor
  let OS := structureSheaf S_pf
  let ir : structurePresheaf S_pf ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1} ≅ OS.obj :=
    CategoryTheory.isoSheafify (etaleTopology S_pf)
      (HodgeAtoms.Stack.structurePresheaf_isSheaf a.source.X)
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points a.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology a.source.X
  have hIrredS : IrreducibleSpace (dmFiniteTypeProperStacks.points a.source.X) := by
    let inclS : StackInGroupoids.Hom a.sourceWhole.W.toStack a.source.X :=
      (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left
    obtain ⟨f, hf_cont, hf_field⟩ := HodgeAtoms.Stack.stackPoints_map_continuous inclS
    have hSurj : Function.Surjective f := by
      intro y
      obtain ⟨⟨S, hS, x⟩, rfl⟩ := Quot.exists_rep y
      have hmem : a.sourceWhole.W.objects.prop (.mk (Opposite.op S)) x := by
        rw [a.source_is_whole]; trivial
      exact ⟨Quot.mk _ ⟨S, hS, ⟨x, hmem⟩⟩, hf_field { S := S, isSpecOfField := hS, x := ⟨x, hmem⟩ }⟩
    have hPre : IsPreirreducible (Set.univ : Set (dmFiniteTypeProperStacks.points a.source.X)) := by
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
      obtain ⟨w, hw⟩ := a.sourceWhole.irreducible.toPreirreducibleSpace.isPreirreducible_univ
        (f ⁻¹' U) (f ⁻¹' V) hU' hV' (by simpa using hUne') (by simpa using hVne')
      exact ⟨f w, by simp at hw ⊢; exact ⟨hw.1, hw.2⟩⟩
    obtain ⟨w0⟩ := a.sourceWhole.irreducible.toNonempty
    exact { toPreirreducibleSpace := ⟨hPre⟩, toNonempty := ⟨f w0⟩ }
  obtain ⟨R', hR'_int, q_R', hq_R', ⟨eM⟩⟩ := exists_trivialized_integral_chart Y W a M
  let R'_et : AlgebraicSpaceEtaleObject S_pf := ⟨AlgSpace.ofScheme.obj R', q_R', hq_R'⟩
  -- Singleton cover injectivity for `M` and sheaf condition for `OS`.
  have hM_sing_inj : ∀ {A B : AlgebraicSpaceEtaleObject S_pf} (α : A ⟶ B)
      (_ : Presieve.singleton α ∈ etalePrecoverage S_pf B) {x : M.val.obj (op B)},
      M.val.map α.op x = 0 → x = 0 := by
    intro A B α hcov x hx
    have hM_type : Presieve.IsSheaf (etaleTopology S_pf) (M.val.presheaf ⋙ forget AddCommGrpCat) :=
      (isSheaf_iff_isSheaf_of_type (etaleTopology S_pf) (M.val.presheaf ⋙ forget AddCommGrpCat)).mp
        ((Presheaf.isSheaf_iff_isSheaf_forget (etaleTopology S_pf) M.val.presheaf
          (forget AddCommGrpCat)).mp M.isSheaf)
    have hM_sing := (Presieve.isSheafFor_iff_generate (Presieve.singleton α)).mpr
      (hM_type (Sieve.generate (Presieve.singleton α)) (Precoverage.generate_mem_toGrothendieck hcov))
    have hcompat : ∀ {T : AlgebraicSpaceEtaleObject S_pf} (g₁ g₂ : T ⟶ A),
        g₁ ≫ α = g₂ ≫ α →
        (M.val.presheaf ⋙ forget AddCommGrpCat).map g₁.op (0 : M.val.obj (op A)) =
          (M.val.presheaf ⋙ forget AddCommGrpCat).map g₂.op (0 : M.val.obj (op A)) := by
      intro T g₁ g₂ _
      change M.val.map g₁.op 0 = M.val.map g₂.op 0
      exact (map_zero (M.val.map g₁.op).hom).trans (map_zero (M.val.map g₂.op).hom).symm
    obtain ⟨_, _, hy_uniq⟩ := (Presieve.isSheafFor_singleton.mp hM_sing) (0 : M.val.obj (op A)) hcompat
    exact (hy_uniq x hx).trans (hy_uniq 0 (map_zero (M.val.map α.op).hom)).symm
  have hOS_sing : ∀ {A B : AlgebraicSpaceEtaleObject S_pf} (α : A ⟶ B)
      (_ : Presieve.singleton α ∈ etalePrecoverage S_pf B),
      Presieve.IsSheafFor (OS.obj ⋙ forget RingCat) (Presieve.singleton α) := by
    intro A B α hcov
    have hOS_type : Presieve.IsSheaf (etaleTopology S_pf) (OS.obj ⋙ forget RingCat) :=
      (isSheaf_iff_isSheaf_of_type (etaleTopology S_pf) (OS.obj ⋙ forget RingCat)).mp
        ((Presheaf.isSheaf_iff_isSheaf_forget (etaleTopology S_pf) OS.obj (forget RingCat)).mp
          OS.property)
    exact (Presieve.isSheafFor_iff_generate (Presieve.singleton α)).mpr
      (hOS_type (Sieve.generate (Presieve.singleton α)) (Precoverage.generate_mem_toGrothendieck hcov))
  -- Step 2: Restrict `R'` to `V_dom` over `r₁.denseOpen ∩ r₂.denseOpen`, read coordinates under `eM`,
  -- and shrink to `O₀` where both coordinates are units.
  have hqR'_open : IsOpenMap (StackPoints.ofScheme q_R') :=
    HodgeAtoms.Stack.etaleChart_isOpenMap q_R' hq_R'
  have hqR'_cont : Continuous (StackPoints.ofScheme q_R') := by
    rw [StackPoints.instTopologicalSpace]
    exact continuous_iSup_rng (i := R')
      (continuous_iSup_rng (i := q_R') continuous_coinduced_rng)
  have hdom_open : IsOpen (r₁.denseOpen.val ∩ r₂.denseOpen.val) :=
    r₁.denseOpen.2.1.inter r₂.denseOpen.2.1
  have hdom_dense : Dense (r₁.denseOpen.val ∩ r₂.denseOpen.val) :=
    r₁.denseOpen.2.2.inter_of_isOpen_left r₂.denseOpen.2.2 r₁.denseOpen.2.1
  let V_dom : R'.Opens := ⟨(StackPoints.ofScheme q_R') ⁻¹' (r₁.denseOpen.val ∩ r₂.denseOpen.val),
    hdom_open.preimage hqR'_cont⟩
  have hV_dom_ne : (V_dom : Set R').Nonempty := by
    obtain ⟨r0⟩ := (inferInstance : Nonempty R')
    have hImgOpen : IsOpen (StackPoints.ofScheme q_R' '' Set.univ) := hqR'_open _ isOpen_univ
    have hImgNe : (StackPoints.ofScheme q_R' '' Set.univ).Nonempty :=
      ⟨StackPoints.ofScheme q_R' r0, ⟨r0, Set.mem_univ _, rfl⟩⟩
    obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ := hdom_dense.inter_open_nonempty _ hImgOpen hImgNe
    exact ⟨x, hx⟩
  have : Nonempty V_dom := hV_dom_ne.to_subtype
  have hV_dom_mem : ∀ (O : R'.Opens) (_ : O ≤ V_dom)
      (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ (zariskiRestrictionObj S_pf R' q_R' hq_R' O).V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme a.source.X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)
          (zariskiRestrictionObj S_pf R' q_R' hq_R' O).v) t ∈
        r₁.denseOpen.val ∩ r₂.denseOpen.val := by
    intro O hOV T g t
    let g' : T ⟶ O.toScheme := yoneda.preimage g.hom
    have hg'_eq : yoneda.map g' = g.hom := yoneda.map_preimage _
    have hpt : dmFiniteTypeProperStacks.pointOfScheme a.source.X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)
          (zariskiRestrictionObj S_pf R' q_R' hq_R' O).v) t =
        StackPoints.ofScheme q_R' (O.ι (g' t)) := by
      have h1 : Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)
          (zariskiRestrictionObj S_pf R' q_R' hq_R' O).v =
          Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g'))
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map O.ι)) q_R') := by
        rw [hg'_eq]; rfl
      exact (congrArg (fun f => dmFiniteTypeProperStacks.pointOfScheme a.source.X T f t) h1).trans
        ((StackPoints.ofScheme_precomp _ g' t).trans (StackPoints.ofScheme_precomp q_R' O.ι (g' t)))
    rw [hpt]
    exact hOV (g' t).2
  let chartIncl (O : R'.Opens) : zariskiRestrictionObj S_pf R' q_R' hq_R' O ⟶ R'_et :=
    ⟨AlgSpace.ofScheme.map O.ι,
      @Iso.refl ((ofAlgSpace (AlgSpace.ofScheme.obj O.toScheme)).toSchPseudofunctor ⟶ S_pf)
        Pseudofunctor.StrongTrans.homCategory (zariskiRestrictionObj S_pf R' q_R' hq_R' O).v⟩
  let ringEquiv (O : R'.Opens) :
      Γ(R', O) ≃+* OS.obj.obj (op (zariskiRestrictionObj S_pf R' q_R' hq_R' O)) :=
    (((R'.restrictFunctorΓ.symm.app (op O)).commRingCatIsoToRingEquiv).trans
      (HodgeAtoms.Stack.representedGlobalSectionsEvaluation O.toScheme).symm).trans
      ((ir.app (op (zariskiRestrictionObj S_pf R' q_R' hq_R' O))).ringCatIsoToRingEquiv)
  let V_dom_et := zariskiRestrictionObj S_pf R' q_R' hq_R' V_dom
  let s₁_dom : M.val.obj (op V_dom_et) :=
    r₁.sectionData.val (op ⟨V_dom_et, fun T g t => (hV_dom_mem V_dom le_rfl T g t).1⟩)
  let s₂_dom : M.val.obj (op V_dom_et) :=
    r₂.sectionData.val (op ⟨V_dom_et, fun T g t => (hV_dom_mem V_dom le_rfl T g t).2⟩)
  let α₁ : OS.obj.obj (op V_dom_et) := eM.inv.val.app (op (Over.mk (chartIncl V_dom))) s₁_dom
  let α₂ : OS.obj.obj (op V_dom_et) := eM.inv.val.app (op (Over.mk (chartIncl V_dom))) s₂_dom
  let b₁ : Γ(R', V_dom) := (ringEquiv V_dom).symm α₁
  let b₂ : Γ(R', V_dom) := (ringEquiv V_dom).symm α₂
  have hvanish_zero : ∀ (r_k : rationalSectionRepresentative a.source.X M)
      (hmem_k : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V_dom_et.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) V_dom_et.v) t ∈
          r_k.denseOpen.val),
      (show M.val.obj (op V_dom_et) from r_k.sectionData.val (op ⟨V_dom_et, hmem_k⟩)) = 0 →
      rationalSection.mk r_k = zeroRationalSection a.source.X M := by
    intro r_k hmem_k hzero
    let pV : StackInGroupoids.Hom (schemeStack V_dom.toScheme) a.source.X := V_dom_et.v
    have hpV : IsRepresentableWith (HoldsViaSome @Etale) pV := V_dom_et.isEtale
    let Bset : Set (dmFiniteTypeProperStacks.points a.source.X) :=
      StackPoints.ofScheme pV '' Set.univ
    have hBOpen : IsOpen Bset := (HodgeAtoms.Stack.etaleChart_isOpenMap pV hpV) _ isOpen_univ
    have hBNe : Bset.Nonempty := by
      obtain ⟨x, hx⟩ := hV_dom_ne
      exact ⟨StackPoints.ofScheme pV ⟨x, hx⟩, ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩⟩
    have hBDense : Dense Bset := by
      have : PreirreducibleSpace (dmFiniteTypeProperStacks.points a.source.X) :=
        hIrredS.toPreirreducibleSpace
      exact hBOpen.dense hBNe
    have hBA : Bset ⊆ r_k.denseOpen.val := by
      rintro _ ⟨x, -, rfl⟩
      have h1 := hmem_k V_dom.toScheme (AlgSpace.ofScheme.map (𝟙 V_dom.toScheme)) x
      have h2 : dmFiniteTypeProperStacks.pointOfScheme a.source.X V_dom.toScheme
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (𝟙 V_dom.toScheme)).hom) V_dom_et.v) x =
          StackPoints.ofScheme pV x := by
        exact (StackPoints.ofScheme_precomp pV (𝟙 V_dom.toScheme) x).trans (by simp)
      exact h2 ▸ h1
    apply rationalSection.sound
    refine ⟨⟨Bset, hBOpen, hBDense⟩, fun y hy => ⟨hBA hy, Set.mem_univ y⟩, fun Usub => ?_⟩
    let Uet : AlgebraicSpaceEtaleObject S_pf := Usub.unop.1
    have hUetB := Usub.unop.2
    obtain ⟨UW, aW, haW⟩ := Uet.V.property.exists_etaleAtlas
    let πW : EtalePresentation Uet.V.obj := ⟨UW, aW, haW⟩
    let tW : StackInGroupoids.Hom (schemeStack UW) a.source.X :=
      (HodgeAtoms.Stack.ofPresheafHom πW.a).vcomp Uet.v
    have htW : IsRepresentableWith (HoldsViaSome @Etale) tW :=
      HodgeAtoms.Stack.compositionRepresentableEtale _ Uet.v
        ((isEtaleSpaceHom_iff _).1 (HodgeAtoms.Stack.isEtaleSpaceHom_of_etaleAtlas _ πW.isEtaleAtlas))
        Uet.isEtale
    let Wsch : AlgebraicSpaceEtaleObject S_pf := ⟨AlgSpace.ofScheme.obj UW, tW, htW⟩
    let αW : Wsch ⟶ Uet :=
      ⟨ObjectProperty.homMk πW.a,
        @Iso.refl ((ofAlgSpace Wsch.V).toSchPseudofunctor ⟶ S_pf)
          Pseudofunctor.StrongTrans.homCategory tW⟩
    have hαW_cov : Presieve.singleton αW ∈ etalePrecoverage S_pf Uet := by
      refine ⟨fun A g hg => ?_, fun x => ?_⟩
      · cases hg; exact HodgeAtoms.Stack.isEtaleSpaceHom_of_etaleAtlas _ πW.isEtaleAtlas
      · refine ⟨Wsch, αW, Presieve.singleton_self αW, ?_⟩
        obtain ⟨r, hr⟩ := HodgeAtoms.Stack.etaleAtlas_points_surjective πW.a πW.isEtaleAtlas x
        exact ⟨schemePoint UW r, hr⟩
    have hWschB : ∀ w : UW, StackPoints.ofScheme tW w ∈ Set.range (StackPoints.ofScheme pV) := fun w => by
      obtain ⟨y, _, hy⟩ := hUetB UW (ObjectProperty.homMk πW.a) w
      exact ⟨y, hy⟩
    have hWschA : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ Wsch.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) Wsch.v) t ∈
          r_k.denseOpen.val := by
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
    obtain ⟨ZR, β, γ, hβ_cov, hZR_pts⟩ := etale_site_cover_and_factor pV hpV tW htW hWschB
    have hZRA : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ ZR.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) ZR.v) t ∈
          r_k.denseOpen.val := fun T g t => by
      rw [hZR_pts T g t]; exact hWschA T (g ≫ β.φ) t
    apply hM_sing_inj αW hαW_cov
    have hnat1 : M.val.map αW.op (r_k.sectionData.val (op ⟨Uet, fun T g t => hBA (hUetB T g t)⟩)) =
        r_k.sectionData.val (op ⟨Wsch, hWschA⟩) :=
      r_k.sectionData.property (show (⟨Wsch, hWschA⟩ : (denseOpenEtaleSubcategory a.source.X r_k.denseOpen)) ⟶
        ⟨Uet, fun T g t => hBA (hUetB T g t)⟩ from ObjectProperty.homMk αW).op
    change M.val.map αW.op (r_k.sectionData.val (op ⟨Uet, fun T g t => hBA (hUetB T g t)⟩)) = 0
    rw [hnat1]
    apply hM_sing_inj β hβ_cov
    have hnat2 : M.val.map β.op (r_k.sectionData.val (op ⟨Wsch, hWschA⟩)) =
        r_k.sectionData.val (op ⟨ZR, hZRA⟩) :=
      r_k.sectionData.property (show (⟨ZR, hZRA⟩ : (denseOpenEtaleSubcategory a.source.X r_k.denseOpen)) ⟶
        ⟨Wsch, hWschA⟩ from ObjectProperty.homMk β).op
    have hnat3 : M.val.map γ.op (show M.val.obj (op V_dom_et) from r_k.sectionData.val (op ⟨V_dom_et, hmem_k⟩)) =
        r_k.sectionData.val (op ⟨ZR, hZRA⟩) :=
      r_k.sectionData.property (show (⟨ZR, hZRA⟩ : (denseOpenEtaleSubcategory a.source.X r_k.denseOpen)) ⟶
        ⟨V_dom_et, hmem_k⟩ from ObjectProperty.homMk γ).op
    rw [hnat2, ← hnat3, hzero]
    exact map_zero (M.val.map γ.op).hom
  have hb₁_ne : b₁ ≠ 0 := by
    intro h0
    have hα₁ : α₁ = 0 := by
      have h := congrArg (ringEquiv V_dom) h0
      simpa [b₁] using h
    have hs₁ : s₁_dom = 0 := by
      have h := congr($(eM.inv_hom_id).val.app (op (Over.mk (chartIncl V_dom))) s₁_dom)
      have h1 : (eM.hom.val.app (op (Over.mk (chartIncl V_dom))) α₁ : M.val.obj (op V_dom_et)) = s₁_dom := h
      have h0' : (eM.hom.val.app (op (Over.mk (chartIncl V_dom))) 0 : M.val.obj (op V_dom_et)) = 0 :=
        map_zero (eM.hom.val.app (op (Over.mk (chartIncl V_dom)))).hom
      exact (h1.symm.trans (congrArg (eM.hom.val.app (op (Over.mk (chartIncl V_dom)))) hα₁)).trans h0'
    exact ht₁ (hr₁.symm.trans (hvanish_zero r₁ (fun T g t => (hV_dom_mem V_dom le_rfl T g t).1) hs₁))
  have hb₂_ne : b₂ ≠ 0 := by
    intro h0
    have hα₂ : α₂ = 0 := by
      have h := congrArg (ringEquiv V_dom) h0
      simpa [b₂] using h
    have hs₂ : s₂_dom = 0 := by
      have h := congr($(eM.inv_hom_id).val.app (op (Over.mk (chartIncl V_dom))) s₂_dom)
      have h1 : (eM.hom.val.app (op (Over.mk (chartIncl V_dom))) α₂ : M.val.obj (op V_dom_et)) = s₂_dom := h
      have h0' : (eM.hom.val.app (op (Over.mk (chartIncl V_dom))) 0 : M.val.obj (op V_dom_et)) = 0 :=
        map_zero (eM.hom.val.app (op (Over.mk (chartIncl V_dom)))).hom
      exact (h1.symm.trans (congrArg (eM.hom.val.app (op (Over.mk (chartIncl V_dom)))) hα₂)).trans h0'
    exact ht₂ (hr₂.symm.trans (hvanish_zero r₂ (fun T g t => (hV_dom_mem V_dom le_rfl T g t).2) hs₂))
  have hb₁₂_ne : b₁ * b₂ ≠ 0 := by
    intro h0
    have h1 := congrArg (R'.germToFunctionField V_dom) h0
    rw [map_mul, map_zero] at h1
    rcases mul_eq_zero.mp h1 with h1 | h2
    · exact hb₁_ne (R'.germToFunctionField_injective V_dom (h1.trans (map_zero _).symm))
    · exact hb₂_ne (R'.germToFunctionField_injective V_dom (h2.trans (map_zero _).symm))
  let O₀ : R'.Opens := R'.basicOpen (b₁ * b₂)
  have hO₀_le : O₀ ≤ V_dom := R'.basicOpen_le (b₁ * b₂)
  have hO₀_ne : (O₀ : Set R').Nonempty := by
    refine ⟨genericPoint R', ?_⟩
    change genericPoint R' ∈ R'.basicOpen (b₁ * b₂)
    rw [R'.mem_basicOpen (b₁ * b₂) (genericPoint R') (Scheme.genericPoint_mem V_dom)]
    exact Ne.isUnit (fun h0 => hb₁₂_ne (R'.germToFunctionField_injective V_dom
      (h0.trans (map_zero _).symm)))
  have hprod_unit : IsUnit (R'.presheaf.map (homOfLE hO₀_le).op (b₁ * b₂)) :=
    RingedSpace.isUnit_res_basicOpen (X := R'.toRingedSpace) (b₁ * b₂)
  rw [map_mul] at hprod_unit
  have hb₁'_unit : IsUnit (R'.presheaf.map (homOfLE hO₀_le).op b₁) :=
    isUnit_of_mul_isUnit_left hprod_unit
  have hb₂'_unit : IsUnit (R'.presheaf.map (homOfLE hO₀_le).op b₂) :=
    isUnit_of_mul_isUnit_right hprod_unit
  let O₀_et := zariskiRestrictionObj S_pf R' q_R' hq_R' O₀
  let jO : O₀_et ⟶ V_dom_et := zariskiRestrictionMap S_pf R' q_R' hq_R' (homOfLE hO₀_le)
  have hjO_incl : jO ≫ chartIncl V_dom = chartIncl O₀ := by
    have hφ : EtaleSiteHom.φ (jO ≫ chartIncl V_dom) = EtaleSiteHom.φ (chartIncl O₀) := by
      apply ObjectProperty.hom_ext
      change yoneda.map (R'.restrictFunctor.map (homOfLE hO₀_le)).left ≫
          yoneda.map (R'.restrictFunctor.obj V_dom).hom =
        yoneda.map (R'.restrictFunctor.obj O₀).hom
      rw [← Functor.map_comp, Over.w]
    refine EtaleSiteHom.ext_α hφ fun B x => ?_
    rw [EtaleSiteHom.comp_α_hom]
    have h1 : (EtaleSiteHom.α (chartIncl V_dom) B ((EtaleSiteHom.φ jO).hom.app B x)).hom = 𝟙 _ :=
      congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk ((EtaleSiteHom.φ jO).hom.app B x))))
        (Pseudofunctor.StrongTrans.isoApp_hom (chartIncl V_dom).iso ⟨B⟩)
    have h2 : (EtaleSiteHom.α (chartIncl O₀) B x).hom = 𝟙 _ :=
      congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
        (Pseudofunctor.StrongTrans.isoApp_hom (chartIncl O₀).iso ⟨B⟩)
    rw [h1, h2]
    change (EtaleSiteHom.α jO B x).hom ≫ 𝟙 _ ≍ 𝟙 _
    rw [Category.comp_id]
    have h3 : (EtaleSiteHom.α jO B x).hom =
        (q_R'.app ⟨B⟩).toFunctor.map (eqToHom (congrArg (fun y => ULift.up.{u + 1} (Discrete.mk y))
          (HodgeAtoms.DMStackDerived.zariskiOpenTriangle_eq R' (R'.restrictFunctor ⋙ Over.forget R')
            (fun W => W.ι) (fun j => Over.w (R'.restrictFunctor.map j)) (homOfLE hO₀_le) B.unop x))) :=
      congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
        (Pseudofunctor.StrongTrans.isoApp_hom jO.iso ⟨B⟩)
    rw [h3]
    have hmap_id : ∀ {a b : _} (h : a = b),
        (q_R'.app ⟨B⟩).toFunctor.map (eqToHom h) ≍ 𝟙 ((q_R'.app ⟨B⟩).toFunctor.obj a) := by
      rintro a _ rfl; simp
    exact hmap_id _
  have hring_res : ∀ (x : Γ(R', V_dom)),
      OS.obj.map jO.op (ringEquiv V_dom x) =
        ringEquiv O₀ (R'.presheaf.map (homOfLE hO₀_le).op x) := fun x =>
    HodgeAtoms.Stack.openRestriction_ringNaturality S_pf R'
      (zariskiRestrictionSiteFunctor S_pf R' q_R' hq_R') (fun _ => rfl) (fun _ => HEq.rfl)
      (fun W => (HodgeAtoms.Stack.representedGlobalSectionsEvaluation W.toScheme).symm.toRingHom.comp
        (R'.restrictFunctorΓ.inv.app (op W)).hom)
      (fun _ _ _ _ => rfl) (homOfLE hO₀_le) x
  let sec₁ (S : AlgebraicSpaceEtaleObject S_pf)
      (hS : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ S.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) S.v) t ∈ r₁.denseOpen.val) :
      M.val.obj (op S) := r₁.sectionData.val (op ⟨S, hS⟩)
  let sec₂ (S : AlgebraicSpaceEtaleObject S_pf)
      (hS : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ S.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) S.v) t ∈ r₂.denseOpen.val) :
      M.val.obj (op S) := r₂.sectionData.val (op ⟨S, hS⟩)
  let u₁ : OS.obj.obj (op O₀_et) := ringEquiv O₀ (R'.presheaf.map (homOfLE hO₀_le).op b₁)
  let u₂ : OS.obj.obj (op O₀_et) := ringEquiv O₀ (R'.presheaf.map (homOfLE hO₀_le).op b₂)
  have hu₂_unit : IsUnit u₂ := hb₂'_unit.map (ringEquiv O₀).toRingHom
  let r₀ : OS.obj.obj (op O₀_et) := u₁ * (hu₂_unit.unit⁻¹ : (OS.obj.obj (op O₀_et))ˣ)
  have hr₁_O₀ : eM.inv.val.app (op (Over.mk (chartIncl O₀)))
      (sec₁ O₀_et (fun T g t => (hV_dom_mem O₀ hO₀_le T g t).1)) = u₁ := by
    let jOver : Over.mk (chartIncl O₀) ⟶ Over.mk (chartIncl V_dom) := Over.homMk jO hjO_incl
    have hnat := ConcreteCategory.congr_hom (eM.inv.val.naturality jOver.op) s₁_dom
    have hr1nat : M.val.map jO.op s₁_dom = sec₁ O₀_et (fun T g t => (hV_dom_mem O₀ hO₀_le T g t).1) :=
      r₁.sectionData.property (show (⟨O₀_et, fun T g t => (hV_dom_mem O₀ hO₀_le T g t).1⟩ :
        denseOpenEtaleSubcategory a.source.X r₁.denseOpen) ⟶
        ⟨V_dom_et, fun T g t => (hV_dom_mem V_dom le_rfl T g t).1⟩ from ObjectProperty.homMk jO).op
    change eM.inv.val.app (op (Over.mk (chartIncl O₀))) (M.val.map jO.op s₁_dom) =
      OS.obj.map jO.op α₁ at hnat
    rw [hr1nat] at hnat
    rw [hnat, show α₁ = ringEquiv V_dom b₁ from ((ringEquiv V_dom).apply_symm_apply α₁).symm]
    exact hring_res b₁
  have hr₂_O₀ : eM.inv.val.app (op (Over.mk (chartIncl O₀)))
      (sec₂ O₀_et (fun T g t => (hV_dom_mem O₀ hO₀_le T g t).2)) = u₂ := by
    let jOver : Over.mk (chartIncl O₀) ⟶ Over.mk (chartIncl V_dom) := Over.homMk jO hjO_incl
    have hnat := ConcreteCategory.congr_hom (eM.inv.val.naturality jOver.op) s₂_dom
    have hr2nat : M.val.map jO.op s₂_dom = sec₂ O₀_et (fun T g t => (hV_dom_mem O₀ hO₀_le T g t).2) :=
      r₂.sectionData.property (show (⟨O₀_et, fun T g t => (hV_dom_mem O₀ hO₀_le T g t).2⟩ :
        denseOpenEtaleSubcategory a.source.X r₂.denseOpen) ⟶
        ⟨V_dom_et, fun T g t => (hV_dom_mem V_dom le_rfl T g t).2⟩ from ObjectProperty.homMk jO).op
    change eM.inv.val.app (op (Over.mk (chartIncl O₀))) (M.val.map jO.op s₂_dom) =
      OS.obj.map jO.op α₂ at hnat
    rw [hr2nat] at hnat
    rw [hnat, show α₂ = ringEquiv V_dom b₂ from ((ringEquiv V_dom).apply_symm_apply α₂).symm]
    exact hring_res b₂
  have hO₀_eq : sec₁ O₀_et (fun T g t => (hV_dom_mem O₀ hO₀_le T g t).1) =
      r₀ • sec₂ O₀_et (fun T g t => (hV_dom_mem O₀ hO₀_le T g t).2) := by
    have hinv_inj : ∀ {x y : M.val.obj (op O₀_et)},
        eM.inv.val.app (op (Over.mk (chartIncl O₀))) x =
          eM.inv.val.app (op (Over.mk (chartIncl O₀))) y → x = y := by
      intro x y h
      have hx := congr($(eM.inv_hom_id).val.app (op (Over.mk (chartIncl O₀))) x)
      have hy := congr($(eM.inv_hom_id).val.app (op (Over.mk (chartIncl O₀))) y)
      exact hx.symm.trans ((congrArg (eM.hom.val.app (op (Over.mk (chartIncl O₀)))) h).trans hy)
    apply hinv_inj
    let v₂ : OS.obj.obj (op O₀_et) :=
      eM.inv.val.app (op (Over.mk (chartIncl O₀)))
        (sec₂ O₀_et (fun T g t => (hV_dom_mem O₀ hO₀_le T g t).2))
    have hsm : (eM.inv.val.app (op (Over.mk (chartIncl O₀)))
        (r₀ • sec₂ O₀_et (fun T g t => (hV_dom_mem O₀ hO₀_le T g t).2)) : OS.obj.obj (op O₀_et)) =
        r₀ * v₂ :=
      (eM.inv.val.app (op (Over.mk (chartIncl O₀)))).hom.map_smul r₀ _
    have hv₂ : v₂ = u₂ := hr₂_O₀
    rw [hr₁_O₀, hsm, hv₂]
    dsimp only [r₀]
    have hinv : (↑(hu₂_unit.unit⁻¹) : OS.obj.obj (op O₀_et)) * u₂ = 1 := by
      have h0 : (↑(hu₂_unit.unit⁻¹) : OS.obj.obj (op O₀_et)) *
          (↑hu₂_unit.unit : OS.obj.obj (op O₀_et)) = 1 := Units.inv_mul hu₂_unit.unit
      rw [hu₂_unit.unit_spec] at h0
      exact h0
    rw [mul_assoc, hinv, mul_one]
  -- Step 3: Descend `r₀` over `A₀ = image(O₀_et)` using uniqueness and étale sheaf descent.
  let pO₀ : StackInGroupoids.Hom (schemeStack O₀.toScheme) a.source.X := O₀_et.v
  have hpO₀ : IsRepresentableWith (HoldsViaSome @Etale) pO₀ := O₀_et.isEtale
  let A₀_set : Set (dmFiniteTypeProperStacks.points a.source.X) :=
    StackPoints.ofScheme pO₀ '' Set.univ
  have hA₀_open : IsOpen A₀_set := (HodgeAtoms.Stack.etaleChart_isOpenMap pO₀ hpO₀) _ isOpen_univ
  have hA₀_ne : A₀_set.Nonempty := by
    obtain ⟨x, hx⟩ := hO₀_ne
    exact ⟨StackPoints.ofScheme pO₀ ⟨x, hx⟩, ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩⟩
  have hA₀_dense : Dense A₀_set := by
    have : PreirreducibleSpace (dmFiniteTypeProperStacks.points a.source.X) :=
      hIrredS.toPreirreducibleSpace
    exact hA₀_open.dense hA₀_ne
  have hA₀_sub : A₀_set ⊆ r₁.denseOpen.val ∩ r₂.denseOpen.val := by
    rintro _ ⟨x, -, rfl⟩
    have h1 := hV_dom_mem O₀ hO₀_le O₀.toScheme (AlgSpace.ofScheme.map (𝟙 O₀.toScheme)) x
    have h2 : dmFiniteTypeProperStacks.pointOfScheme a.source.X O₀.toScheme
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (𝟙 O₀.toScheme)).hom) O₀_et.v) x =
        StackPoints.ofScheme pO₀ x :=
      (StackPoints.ofScheme_precomp pO₀ (𝟙 O₀.toScheme) x).trans (by simp)
    exact h2 ▸ h1
  let A₀ : {s : Set (dmFiniteTypeProperStacks.points a.source.X) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) s ∧
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) s} :=
    ⟨A₀_set, hA₀_open, hA₀_dense⟩
  have hUniq : ∀ (Z : denseOpenEtaleSubcategory a.source.X A₀)
      (x y : OS.obj.obj (op Z.1)),
      x • sec₂ Z.1 (fun T g t => (hA₀_sub (Z.2 T g t)).2) =
        y • sec₂ Z.1 (fun T g t => (hA₀_sub (Z.2 T g t)).2) →
      x = y := by
    intro Z x y hxy
    obtain ⟨UW, aW, haW⟩ := Z.1.V.property.exists_etaleAtlas
    let πW : EtalePresentation Z.1.V.obj := ⟨UW, aW, haW⟩
    let tW : StackInGroupoids.Hom (schemeStack UW) a.source.X :=
      (HodgeAtoms.Stack.ofPresheafHom πW.a).vcomp Z.1.v
    have htW : IsRepresentableWith (HoldsViaSome @Etale) tW :=
      HodgeAtoms.Stack.compositionRepresentableEtale _ Z.1.v
        ((isEtaleSpaceHom_iff _).1 (HodgeAtoms.Stack.isEtaleSpaceHom_of_etaleAtlas _ πW.isEtaleAtlas))
        Z.1.isEtale
    let Wsch : AlgebraicSpaceEtaleObject S_pf := ⟨AlgSpace.ofScheme.obj UW, tW, htW⟩
    let αW : Wsch ⟶ Z.1 :=
      ⟨ObjectProperty.homMk πW.a,
        @Iso.refl ((ofAlgSpace Wsch.V).toSchPseudofunctor ⟶ S_pf)
          Pseudofunctor.StrongTrans.homCategory tW⟩
    have hαW_cov : Presieve.singleton αW ∈ etalePrecoverage S_pf Z.1 := by
      refine ⟨fun A g hg => ?_, fun pt => ?_⟩
      · cases hg; exact HodgeAtoms.Stack.isEtaleSpaceHom_of_etaleAtlas _ πW.isEtaleAtlas
      · refine ⟨Wsch, αW, Presieve.singleton_self αW, ?_⟩
        obtain ⟨r, hr⟩ := HodgeAtoms.Stack.etaleAtlas_points_surjective πW.a πW.isEtaleAtlas pt
        exact ⟨schemePoint UW r, hr⟩
    have hWschA₀ : ∀ w : UW, StackPoints.ofScheme tW w ∈ Set.range (StackPoints.ofScheme pO₀) := fun w => by
      obtain ⟨y', _, hy'⟩ := Z.2 UW (ObjectProperty.homMk πW.a) w
      exact ⟨y', hy'⟩
    have hWsch_mem : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ Wsch.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) Wsch.v) t ∈ A₀_set := by
      intro T g t
      let g' : T ⟶ UW := yoneda.preimage g.hom
      have hg' : yoneda.map g' = g.hom := yoneda.map_preimage _
      have hpt : dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) tW) t =
          StackPoints.ofScheme tW (g' t) := by
        rw [← hg']; exact StackPoints.ofScheme_precomp tW g' t
      rw [hpt]
      obtain ⟨y', hy'⟩ := hWschA₀ (g' t)
      exact ⟨y', Set.mem_univ _, hy'⟩
    obtain ⟨ZR, β, γ, hβ_cov, hZR_pts⟩ := etale_site_cover_and_factor pO₀ hpO₀ tW htW hWschA₀
    have hZR_mem : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ ZR.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) ZR.v) t ∈ A₀_set :=
      fun T g t => by rw [hZR_pts T g t]; exact hWsch_mem T (g ≫ β.φ) t
    have hOS_inj : ∀ {A B : AlgebraicSpaceEtaleObject S_pf} (α : A ⟶ B)
        (_ : Presieve.singleton α ∈ etalePrecoverage S_pf B) {a₁ a₂ : OS.obj.obj (op B)},
        OS.obj.map α.op a₁ = OS.obj.map α.op a₂ → a₁ = a₂ := by
      intro A B α hcov a₁ a₂ h
      have hcompat : ∀ {T : AlgebraicSpaceEtaleObject S_pf} (g₁ g₂ : T ⟶ A),
          g₁ ≫ α = g₂ ≫ α →
          OS.obj.map g₁.op (OS.obj.map α.op a₁) = OS.obj.map g₂.op (OS.obj.map α.op a₁) := by
        intro T g₁ g₂ hg
        change (OS.obj.map α.op ≫ OS.obj.map g₁.op) a₁ = (OS.obj.map α.op ≫ OS.obj.map g₂.op) a₁
        rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hg]
      obtain ⟨_, _, hy_uniq⟩ := (Presieve.isSheafFor_singleton.mp (hOS_sing α hcov))
        (OS.obj.map α.op a₁) hcompat
      exact (hy_uniq a₁ rfl).trans (hy_uniq a₂ h.symm).symm
    apply hOS_inj αW hαW_cov
    apply hOS_inj β hβ_cov
    let δ : ZR ⟶ Z.1 := β ≫ αW
    have hpull := congrArg (M.val.map δ.op) hxy
    have hsm : ∀ (c : OS.obj.obj (op Z.1)),
        M.val.map δ.op (c • sec₂ Z.1 (fun T g t => (hA₀_sub (Z.2 T g t)).2)) =
          OS.obj.map δ.op c • sec₂ ZR (fun T g t => (hA₀_sub (hZR_mem T g t)).2) := by
      intro c
      rw [M.val.map_smul]
      congr 1
      exact r₂.sectionData.property (show (⟨ZR, fun T g t => (hA₀_sub (hZR_mem T g t)).2⟩ :
        denseOpenEtaleSubcategory a.source.X r₂.denseOpen) ⟶
        ⟨Z.1, fun T g t => (hA₀_sub (Z.2 T g t)).2⟩ from ObjectProperty.homMk δ).op
    rw [hsm x, hsm y] at hpull
    have hr₂_ZR : sec₂ ZR (fun T g t => (hA₀_sub (hZR_mem T g t)).2) =
        M.val.map γ.op (sec₂ O₀_et (fun T g t => (hV_dom_mem O₀ hO₀_le T g t).2)) :=
      (r₂.sectionData.property (show (⟨ZR, fun T g t => (hA₀_sub (hZR_mem T g t)).2⟩ :
        denseOpenEtaleSubcategory a.source.X r₂.denseOpen) ⟶
        ⟨O₀_et, fun T g t => (hV_dom_mem O₀ hO₀_le T g t).2⟩ from ObjectProperty.homMk γ).op).symm
    let γOver : Over.mk (γ ≫ chartIncl O₀) ⟶ Over.mk (chartIncl O₀) := Over.homMk γ rfl
    have heM_ZR : eM.inv.val.app (op (Over.mk (γ ≫ chartIncl O₀)))
        (sec₂ ZR (fun T g t => (hA₀_sub (hZR_mem T g t)).2)) =
        OS.obj.map γ.op u₂ := by
      rw [hr₂_ZR]
      have hnat := ConcreteCategory.congr_hom (eM.inv.val.naturality γOver.op)
        (sec₂ O₀_et (fun T g t => (hV_dom_mem O₀ hO₀_le T g t).2))
      change eM.inv.val.app (op (Over.mk (γ ≫ chartIncl O₀)))
          (M.val.map γ.op (sec₂ O₀_et (fun T g t => (hV_dom_mem O₀ hO₀_le T g t).2))) =
        OS.obj.map γ.op (eM.inv.val.app (op (Over.mk (chartIncl O₀)))
          (sec₂ O₀_et (fun T g t => (hV_dom_mem O₀ hO₀_le T g t).2))) at hnat
      rw [hnat, hr₂_O₀]
    have hmul := congrArg (eM.inv.val.app (op (Over.mk (γ ≫ chartIncl O₀)))) hpull
    have hsm_inv : ∀ (c : OS.obj.obj (op ZR)),
        eM.inv.val.app (op (Over.mk (γ ≫ chartIncl O₀)))
          (c • sec₂ ZR (fun T g t => (hA₀_sub (hZR_mem T g t)).2)) =
          c * OS.obj.map γ.op u₂ := by
      intro c
      let vZ : OS.obj.obj (op ZR) :=
        eM.inv.val.app (op (Over.mk (γ ≫ chartIncl O₀)))
          (sec₂ ZR (fun T g t => (hA₀_sub (hZR_mem T g t)).2))
      have h : (eM.inv.val.app (op (Over.mk (γ ≫ chartIncl O₀)))
          (c • sec₂ ZR (fun T g t => (hA₀_sub (hZR_mem T g t)).2)) : OS.obj.obj (op ZR)) =
          c * vZ :=
        (eM.inv.val.app (op (Over.mk (γ ≫ chartIncl O₀)))).hom.map_smul c _
      have hvZ : vZ = OS.obj.map γ.op u₂ := heM_ZR
      rw [h, hvZ]
    rw [hsm_inv, hsm_inv] at hmul
    have hu₂_γ : IsUnit (OS.obj.map γ.op u₂) := hu₂_unit.map (OS.obj.map γ.op).hom
    have hδ_eq : OS.obj.map δ.op x = OS.obj.map δ.op y := hu₂_γ.mul_right_cancel hmul
    simpa [δ] using hδ_eq
  have hEx : ∀ Z : denseOpenEtaleSubcategory a.source.X A₀,
      ∃ c : OS.obj.obj (op Z.1),
        sec₁ Z.1 (fun T g t => (hA₀_sub (Z.2 T g t)).1) =
          c • sec₂ Z.1 (fun T g t => (hA₀_sub (Z.2 T g t)).2) := by
    intro Z
    obtain ⟨UW, aW, haW⟩ := Z.1.V.property.exists_etaleAtlas
    let πW : EtalePresentation Z.1.V.obj := ⟨UW, aW, haW⟩
    let tW : StackInGroupoids.Hom (schemeStack UW) a.source.X :=
      (HodgeAtoms.Stack.ofPresheafHom πW.a).vcomp Z.1.v
    have htW : IsRepresentableWith (HoldsViaSome @Etale) tW :=
      HodgeAtoms.Stack.compositionRepresentableEtale _ Z.1.v
        ((isEtaleSpaceHom_iff _).1 (HodgeAtoms.Stack.isEtaleSpaceHom_of_etaleAtlas _ πW.isEtaleAtlas))
        Z.1.isEtale
    let Wsch : AlgebraicSpaceEtaleObject S_pf := ⟨AlgSpace.ofScheme.obj UW, tW, htW⟩
    let αW : Wsch ⟶ Z.1 :=
      ⟨ObjectProperty.homMk πW.a,
        @Iso.refl ((ofAlgSpace Wsch.V).toSchPseudofunctor ⟶ S_pf)
          Pseudofunctor.StrongTrans.homCategory tW⟩
    have hαW_cov : Presieve.singleton αW ∈ etalePrecoverage S_pf Z.1 := by
      refine ⟨fun A g hg => ?_, fun pt => ?_⟩
      · cases hg; exact HodgeAtoms.Stack.isEtaleSpaceHom_of_etaleAtlas _ πW.isEtaleAtlas
      · refine ⟨Wsch, αW, Presieve.singleton_self αW, ?_⟩
        obtain ⟨r, hr⟩ := HodgeAtoms.Stack.etaleAtlas_points_surjective πW.a πW.isEtaleAtlas pt
        exact ⟨schemePoint UW r, hr⟩
    have hWschA₀ : ∀ w : UW, StackPoints.ofScheme tW w ∈ Set.range (StackPoints.ofScheme pO₀) := fun w => by
      obtain ⟨y', _, hy'⟩ := Z.2 UW (ObjectProperty.homMk πW.a) w
      exact ⟨y', hy'⟩
    have hWsch_mem : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ Wsch.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) Wsch.v) t ∈ A₀_set := by
      intro T g t
      let g' : T ⟶ UW := yoneda.preimage g.hom
      have hg' : yoneda.map g' = g.hom := yoneda.map_preimage _
      have hpt : dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) tW) t =
          StackPoints.ofScheme tW (g' t) := by
        rw [← hg']; exact StackPoints.ofScheme_precomp tW g' t
      rw [hpt]
      obtain ⟨y', hy'⟩ := hWschA₀ (g' t)
      exact ⟨y', Set.mem_univ _, hy'⟩
    obtain ⟨ZR, β, γ, hβ_cov, hZR_pts⟩ := etale_site_cover_and_factor pO₀ hpO₀ tW htW hWschA₀
    let β' : ZR ⟶ Wsch := β
    let γ' : ZR ⟶ O₀_et := γ
    have hZR_mem : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ ZR.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) ZR.v) t ∈ A₀_set :=
      fun T g t => by rw [hZR_pts T g t]; exact hWsch_mem T (g ≫ β.φ) t
    let cZR : OS.obj.obj (op ZR) := OS.obj.map γ'.op r₀
    have hcZR_eq : sec₁ ZR (fun T g t => (hA₀_sub (hZR_mem T g t)).1) =
        cZR • sec₂ ZR (fun T g t => (hA₀_sub (hZR_mem T g t)).2) := by
      have h1 : M.val.map γ'.op (sec₁ O₀_et (fun T g t => (hV_dom_mem O₀ hO₀_le T g t).1)) =
          sec₁ ZR (fun T g t => (hA₀_sub (hZR_mem T g t)).1) :=
        r₁.sectionData.property (show (⟨ZR, fun T g t => (hA₀_sub (hZR_mem T g t)).1⟩ :
          denseOpenEtaleSubcategory a.source.X r₁.denseOpen) ⟶
          ⟨O₀_et, fun T g t => (hV_dom_mem O₀ hO₀_le T g t).1⟩ from ObjectProperty.homMk γ').op
      have h2 : M.val.map γ'.op (sec₂ O₀_et (fun T g t => (hV_dom_mem O₀ hO₀_le T g t).2)) =
          sec₂ ZR (fun T g t => (hA₀_sub (hZR_mem T g t)).2) :=
        r₂.sectionData.property (show (⟨ZR, fun T g t => (hA₀_sub (hZR_mem T g t)).2⟩ :
          denseOpenEtaleSubcategory a.source.X r₂.denseOpen) ⟶
          ⟨O₀_et, fun T g t => (hV_dom_mem O₀ hO₀_le T g t).2⟩ from ObjectProperty.homMk γ').op
      have hsm_γ : M.val.map γ'.op (r₀ • sec₂ O₀_et (fun T g t => (hV_dom_mem O₀ hO₀_le T g t).2)) =
          cZR • M.val.map γ'.op (sec₂ O₀_et (fun T g t => (hV_dom_mem O₀ hO₀_le T g t).2)) :=
        M.val.map_smul γ'.op r₀ _
      rw [← h1, ← h2, hO₀_eq, hsm_γ]
      rfl
    have hPullMem : ∀ {X₁ X₂ : AlgebraicSpaceEtaleObject S_pf} (f : X₁ ⟶ X₂),
        (∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ X₂.V) (t : T),
          dmFiniteTypeProperStacks.pointOfScheme a.source.X T
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) X₂.v) t ∈ A₀_set) →
        ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ X₁.V) (t : T),
          dmFiniteTypeProperStacks.pointOfScheme a.source.X T
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) X₁.v) t ∈ A₀_set := by
      intro X₁ X₂ f hX₂ T g t
      have hpt : dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) X₁.v) t =
          dmFiniteTypeProperStacks.pointOfScheme a.source.X T
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (g ≫ f.φ).hom) X₂.v) t := by
        let f₁ : (ofAlgSpace (AlgSpace.ofScheme.obj T)).toSchPseudofunctor ⟶ S_pf :=
          HodgeAtoms.Stack.ofPresheafHom g.hom ≫ X₁.v
        let f₂ : (ofAlgSpace (AlgSpace.ofScheme.obj T)).toSchPseudofunctor ⟶ S_pf :=
          HodgeAtoms.Stack.ofPresheafHom (g ≫ f.φ).hom ≫ X₂.v
        have eComp : HodgeAtoms.Stack.ofPresheafHom g.hom ≫ HodgeAtoms.Stack.ofPresheafHom f.φ.hom ≅
            HodgeAtoms.Stack.ofPresheafHom (g ≫ f.φ).hom :=
          (Pseudofunctor.ofPresheafMapComp.{u + 1} g.hom f.φ.hom).symm
        have hIso : @Iso ((ofAlgSpace (AlgSpace.ofScheme.obj T)).toSchPseudofunctor ⟶ S_pf)
            Pseudofunctor.StrongTrans.homCategory f₁ f₂ :=
          whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom g.hom) f.iso ≪≫
            (α_ (HodgeAtoms.Stack.ofPresheafHom g.hom) (HodgeAtoms.Stack.ofPresheafHom f.φ.hom) X₂.v).symm ≪≫
            whiskerRightIso eComp X₂.v
        refine Quot.sound ⟨Spec (T.residueField t), ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          𝟙 _, 𝟙 _, ⟨?_⟩⟩
        exact (Cat.Hom.toNatIso (S_pf.mapId _)).app _ ≪≫
          (S_pf.map (T.fromSpecResidueField t).op.toLoc).toFunctor.mapIso
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hIso ⟨op T⟩)).app ⟨⟨𝟙 T⟩⟩) ≪≫
          ((Cat.Hom.toNatIso (S_pf.mapId _)).app _).symm
      rw [hpt]
      exact hX₂ T (g ≫ f.φ) t
    obtain ⟨cW, hcW_pull, -⟩ := (Presieve.isSheafFor_singleton.mp (hOS_sing β hβ_cov)) cZR (by
      intro T g₁ g₂ _
      have hT_mem := hPullMem g₁ hZR_mem
      apply hUniq ⟨T, hT_mem⟩
      have hpull_eq : ∀ (g : T ⟶ ZR),
          OS.obj.map g.op cZR • sec₂ T (fun S' g' t' => (hA₀_sub (hT_mem S' g' t')).2) =
            sec₁ T (fun S' g' t' => (hA₀_sub (hT_mem S' g' t')).1) := by
        intro g
        have h1 : M.val.map g.op (sec₁ ZR (fun S' g' t' => (hA₀_sub (hZR_mem S' g' t')).1)) =
            sec₁ T (fun S' g' t' => (hA₀_sub (hT_mem S' g' t')).1) :=
          r₁.sectionData.property (show (⟨T, fun S' g' t' => (hA₀_sub (hT_mem S' g' t')).1⟩ :
            denseOpenEtaleSubcategory a.source.X r₁.denseOpen) ⟶
            ⟨ZR, fun S' g' t' => (hA₀_sub (hZR_mem S' g' t')).1⟩ from ObjectProperty.homMk g).op
        have h2 : M.val.map g.op (sec₂ ZR (fun S' g' t' => (hA₀_sub (hZR_mem S' g' t')).2)) =
            sec₂ T (fun S' g' t' => (hA₀_sub (hT_mem S' g' t')).2) :=
          r₂.sectionData.property (show (⟨T, fun S' g' t' => (hA₀_sub (hT_mem S' g' t')).2⟩ :
            denseOpenEtaleSubcategory a.source.X r₂.denseOpen) ⟶
            ⟨ZR, fun S' g' t' => (hA₀_sub (hZR_mem S' g' t')).2⟩ from ObjectProperty.homMk g).op
        rw [← h1, ← h2, hcZR_eq, M.val.map_smul]
        rfl
      exact (hpull_eq g₁).trans (hpull_eq g₂).symm)
    let cW' : (structureSheaf a.source.X.toSchPseudofunctor).obj.obj (op Wsch) := cW
    have hcW_pull' : (structureSheaf a.source.X.toSchPseudofunctor).obj.map β'.op cW' = cZR := hcW_pull
    have hcW_eq : sec₁ Wsch (fun T g t => (hA₀_sub (hWsch_mem T g t)).1) =
        cW' • sec₂ Wsch (fun T g t => (hA₀_sub (hWsch_mem T g t)).2) := by
      apply sub_eq_zero.mp
      apply hM_sing_inj β' hβ_cov
      rw [map_sub, M.val.map_smul]
      have h1 : M.val.map β'.op (sec₁ Wsch (fun T g t => (hA₀_sub (hWsch_mem T g t)).1)) =
          sec₁ ZR (fun T g t => (hA₀_sub (hZR_mem T g t)).1) :=
        r₁.sectionData.property (show (⟨ZR, fun T g t => (hA₀_sub (hZR_mem T g t)).1⟩ :
          denseOpenEtaleSubcategory a.source.X r₁.denseOpen) ⟶
          ⟨Wsch, fun T g t => (hA₀_sub (hWsch_mem T g t)).1⟩ from ObjectProperty.homMk β').op
      have h2 : M.val.map β'.op (sec₂ Wsch (fun T g t => (hA₀_sub (hWsch_mem T g t)).2)) =
          sec₂ ZR (fun T g t => (hA₀_sub (hZR_mem T g t)).2) :=
        r₂.sectionData.property (show (⟨ZR, fun T g t => (hA₀_sub (hZR_mem T g t)).2⟩ :
          denseOpenEtaleSubcategory a.source.X r₂.denseOpen) ⟶
          ⟨Wsch, fun T g t => (hA₀_sub (hWsch_mem T g t)).2⟩ from ObjectProperty.homMk β').op
      rw [h1, h2, hcW_pull', hcZR_eq]
      exact sub_self _
    obtain ⟨cZ, hcZ_pull, -⟩ := (Presieve.isSheafFor_singleton.mp (hOS_sing αW hαW_cov)) cW' (by
      intro T g₁ g₂ _
      have hT_mem := hPullMem g₁ hWsch_mem
      apply hUniq ⟨T, hT_mem⟩
      have hpull_eq : ∀ (g : T ⟶ Wsch),
          OS.obj.map g.op cW' • sec₂ T (fun S' g' t' => (hA₀_sub (hT_mem S' g' t')).2) =
            sec₁ T (fun S' g' t' => (hA₀_sub (hT_mem S' g' t')).1) := by
        intro g
        have h1 : M.val.map g.op (sec₁ Wsch (fun S' g' t' => (hA₀_sub (hWsch_mem S' g' t')).1)) =
            sec₁ T (fun S' g' t' => (hA₀_sub (hT_mem S' g' t')).1) :=
          r₁.sectionData.property (show (⟨T, fun S' g' t' => (hA₀_sub (hT_mem S' g' t')).1⟩ :
            denseOpenEtaleSubcategory a.source.X r₁.denseOpen) ⟶
            ⟨Wsch, fun S' g' t' => (hA₀_sub (hWsch_mem S' g' t')).1⟩ from ObjectProperty.homMk g).op
        have h2 : M.val.map g.op (sec₂ Wsch (fun S' g' t' => (hA₀_sub (hWsch_mem S' g' t')).2)) =
            sec₂ T (fun S' g' t' => (hA₀_sub (hT_mem S' g' t')).2) :=
          r₂.sectionData.property (show (⟨T, fun S' g' t' => (hA₀_sub (hT_mem S' g' t')).2⟩ :
            denseOpenEtaleSubcategory a.source.X r₂.denseOpen) ⟶
            ⟨Wsch, fun S' g' t' => (hA₀_sub (hWsch_mem S' g' t')).2⟩ from ObjectProperty.homMk g).op
        rw [← h1, ← h2, hcW_eq, M.val.map_smul]
        rfl
      exact (hpull_eq g₁).trans (hpull_eq g₂).symm)
    let cZ' : (structureSheaf a.source.X.toSchPseudofunctor).obj.obj (op Z.1) := cZ
    have hcZ_pull' : (structureSheaf a.source.X.toSchPseudofunctor).obj.map αW.op cZ' = cW' := hcZ_pull
    refine ⟨cZ', ?_⟩
    apply sub_eq_zero.mp
    apply hM_sing_inj αW hαW_cov
    rw [map_sub, M.val.map_smul]
    have h1 : M.val.map αW.op (sec₁ Z.1 (fun T g t => (hA₀_sub (Z.2 T g t)).1)) =
        sec₁ Wsch (fun T g t => (hA₀_sub (hWsch_mem T g t)).1) :=
      r₁.sectionData.property (show (⟨Wsch, fun T g t => (hA₀_sub (hWsch_mem T g t)).1⟩ :
        denseOpenEtaleSubcategory a.source.X r₁.denseOpen) ⟶
        ⟨Z.1, fun T g t => (hA₀_sub (Z.2 T g t)).1⟩ from ObjectProperty.homMk αW).op
    have h2 : M.val.map αW.op (sec₂ Z.1 (fun T g t => (hA₀_sub (Z.2 T g t)).2)) =
        sec₂ Wsch (fun T g t => (hA₀_sub (hWsch_mem T g t)).2) :=
      r₂.sectionData.property (show (⟨Wsch, fun T g t => (hA₀_sub (hWsch_mem T g t)).2⟩ :
        denseOpenEtaleSubcategory a.source.X r₂.denseOpen) ⟶
        ⟨Z.1, fun T g t => (hA₀_sub (Z.2 T g t)).2⟩ from ObjectProperty.homMk αW).op
    rw [h1, h2, hcZ_pull', hcW_eq]
    exact sub_self _
  let r : rationalSectionRepresentative a.source.X (SheafOfModules.unit OS) :=
    { denseOpen := A₀
      sectionData :=
        ⟨fun Z => (hEx Z.unop).choose, by
          intro Z₁ Z₂ f
          apply hUniq Z₂.unop
          have hspec₁ := (hEx Z₁.unop).choose_spec
          have hspec₂ := (hEx Z₂.unop).choose_spec
          have h1 := r₁.sectionData.property (show (⟨Z₂.unop.1, fun T g t => (hA₀_sub (Z₂.unop.2 T g t)).1⟩ :
            denseOpenEtaleSubcategory a.source.X r₁.denseOpen) ⟶
            ⟨Z₁.unop.1, fun T g t => (hA₀_sub (Z₁.unop.2 T g t)).1⟩ from ObjectProperty.homMk f.unop.hom).op
          have h2 := r₂.sectionData.property (show (⟨Z₂.unop.1, fun T g t => (hA₀_sub (Z₂.unop.2 T g t)).2⟩ :
            denseOpenEtaleSubcategory a.source.X r₂.denseOpen) ⟶
            ⟨Z₁.unop.1, fun T g t => (hA₀_sub (Z₁.unop.2 T g t)).2⟩ from ObjectProperty.homMk f.unop.hom).op
          change M.val.map f.unop.hom.op _ = _ at h1 h2
          have hpull := congrArg (M.val.map f.unop.hom.op) hspec₁
          rw [h1, M.val.map_smul, h2] at hpull
          exact hpull.symm.trans hspec₂⟩ }
  have hr_ne : rationalSection.mk r ≠ zeroRationalSection a.source.X (SheafOfModules.unit OS) := by
    intro hr0
    have collapse : ∀ {x y : rationalSectionRepresentative a.source.X (SheafOfModules.unit OS)},
        rationalSection.mk x = rationalSection.mk y →
        rationalSectionGermRelation a.source.X (SheafOfModules.unit OS) x y := by
      intro x y hxy
      have heqv := rationalSection.mk_eq_mk.mp hxy
      clear hxy
      induction heqv with
      | rel _ _ h => exact h
      | refl z => exact ⟨z.1, Set.subset_inter subset_rfl subset_rfl, fun _ => rfl⟩
      | symm _ _ _ ih =>
        obtain ⟨B, hB, heq⟩ := ih
        exact ⟨B, hB.trans (Set.inter_comm _ _).subset, fun V => (heq V).symm⟩
      | trans _ _ _ _ _ ih₁ ih₂ =>
        obtain ⟨B₁, hB₁, heq₁⟩ := ih₁
        obtain ⟨B₂, hB₂, heq₂⟩ := ih₂
        refine ⟨⟨B₁.1 ∩ B₂.1, B₁.2.1.inter B₂.2.1, B₁.2.2.inter_of_isOpen_left B₂.2.2 B₁.2.1⟩,
          fun p hp => ⟨(hB₁ hp.1).1, (hB₂ hp.2).2⟩, fun V =>
            (heq₁ (op ⟨V.unop.1, fun T g t => (V.unop.2 T g t).1⟩)).trans
              (heq₂ (op ⟨V.unop.1, fun T g t => (V.unop.2 T g t).2⟩))⟩
    obtain ⟨B, hBA, hBeq⟩ := collapse hr0
    have ht₁0 : rationalSection.mk r₁ = zeroRationalSection a.source.X M := by
      apply rationalSection.sound
      refine ⟨B, fun p hp => ⟨(hA₀_sub (hBA hp).1).1, Set.mem_univ p⟩, fun V => ?_⟩
      have hspec := (hEx ⟨V.unop.1, fun T g t => (hBA (V.unop.2 T g t)).1⟩).choose_spec
      have hrV : (hEx ⟨V.unop.1, fun T g t => (hBA (V.unop.2 T g t)).1⟩).choose = 0 := hBeq V
      change sec₁ V.unop.1 (fun T g t => (hA₀_sub (hBA (V.unop.2 T g t)).1).1) = 0
      rw [hspec, hrV, zero_smul]
    exact ht₁ (hr₁.symm.trans ht₁0)
  exact ⟨r, hA₀_sub, hr_ne, fun S hS _ _ => (hEx ⟨S, hS⟩).choose_spec,
    fun Z _ _ _ => hUniq Z _ _⟩

@[blueprint "exists_unit_eq_chart_ratio.exists_unit_ratio_rep"]
theorem exists_unit_ratio_rep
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
    ∃ r : rationalSectionRepresentative a.source.X
        (SheafOfModules.unit (structureSheaf a.source.X.toSchPseudofunctor)),
      r.denseOpen.val ⊆ r₁.denseOpen.val ∩ r₂.denseOpen.val ∧
      rationalSection.mk r ≠ zeroRationalSection a.source.X
        (SheafOfModules.unit (structureSheaf a.source.X.toSchPseudofunctor)) ∧
      ∀ (S : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor)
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
            (show M.val.obj (op S) from r₂.sectionData.val (op ⟨S, hS₂⟩)) := by
  obtain ⟨r, hsub, hne, he, -⟩ :=
    exists_unit_ratio_rep_cancel Y W a M t₁ t₂ ht₁ ht₂ r₁ r₂ hr₁ hr₂
  exact ⟨r, hsub, hne, he⟩

end HodgeAtoms.Stack
