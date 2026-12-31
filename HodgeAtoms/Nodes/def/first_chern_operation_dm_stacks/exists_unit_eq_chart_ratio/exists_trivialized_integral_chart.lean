module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_etale_chart
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_has_isos
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_has_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.normal_components.irreducible_component_open_integral

public section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

@[blueprint "exists_unit_eq_chart_ratio.exists_trivialized_integral_chart"]
theorem exists_trivialized_integral_chart
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor) M] :
    ∃ (R' : Scheme.{u})
      (_ : AlgebraicGeometry.IsIntegral R')
      (q_R' : StackInGroupoids.Hom (schemeStack R') a.source.X)
      (hq_R' : IsRepresentableWith (HoldsViaSome @Etale) q_R'),
      Nonempty (_root_.SheafOfModules.unit
          ((structureSheaf a.source.X.toSchPseudofunctor).over
            (⟨AlgSpace.ofScheme.obj R', q_R', hq_R'⟩ :
              AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor)) ≅
        M.over ⟨AlgSpace.ofScheme.obj R', q_R', hq_R'⟩) := by
  classical
  let S_pf := a.source.X.toSchPseudofunctor
  let OS := structureSheaf S_pf
  obtain ⟨c₀⟩ := sectionOrderChartEtale_exists Y W a a.sourceWhole
  let R₀_et : AlgebraicSpaceEtaleObject S_pf := ⟨AlgSpace.ofScheme.obj c₀.U, c₀.p, c₀.hp⟩
  obtain ⟨locGen, hlocInv⟩ :=
    (inferInstance : TauCeti.SheafOfModules.IsInvertible (R := OS) M).exists_isInvertible
  have : (etalePrecoverage S_pf).HasIsos := HodgeAtoms.Stack.etalePrecoverage_hasIsos S_pf
  have : (etalePrecoverage S_pf).HasPullbacks := HodgeAtoms.Stack.etalePrecoverage_hasPullbacks S_pf
  have : (etalePrecoverage S_pf).IsStableUnderBaseChange :=
    HodgeAtoms.Stack.etalePrecoverage_stableBaseChange S_pf
  have : (etalePrecoverage S_pf).IsStableUnderComposition :=
    HodgeAtoms.Stack.etalePrecoverage_stableComposition S_pf
  obtain ⟨Tcov, hTcov, hTcov_le⟩ :=
    (Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition
      (J := etalePrecoverage S_pf)).mp (locGen.coversTop R₀_et)
  obtain ⟨Z_tr, fZ, hfZ_T, yZ, _⟩ := hTcov.2 (schemePoint c₀.U c₀.u)
  have hfZ : Sieve.ofObjects locGen.X R₀_et fZ := hTcov_le Z_tr fZ hfZ_T
  obtain ⟨iZ, ⟨gZ⟩⟩ := (Sieve.mem_ofObjects_iff ..).mp hfZ
  obtain ⟨U_Z, a_Z, ha_Z⟩ := Z_tr.V.property.exists_etaleAtlas
  let πZ : EtalePresentation Z_tr.V.obj := ⟨U_Z, a_Z, ha_Z⟩
  obtain ⟨r₁_pt, _⟩ := HodgeAtoms.Stack.etaleAtlas_points_surjective πZ.a πZ.isEtaleAtlas yZ
  let h₁ : πZ.U ⟶ c₀.U := yoneda.preimage (πZ.a ≫ (EtaleSiteHom.φ fZ).hom)
  have hh₁_eq : yoneda.map h₁ = πZ.a ≫ (EtaleSiteHom.φ fZ).hom := yoneda.map_preimage _
  have hh₁_etale : Etale h₁ := by
    rw [HodgeAtoms.Stack.schemeYoneda_morphism_isEtale_iff c₀.U πZ.U h₁]
    have h1 : IsEtaleSpaceHom (ObjectProperty.homMk πZ.a : AlgSpace.ofScheme.obj πZ.U ⟶ Z_tr.V) :=
      HodgeAtoms.Stack.isEtaleSpaceHom_of_etaleAtlas _ πZ.isEtaleAtlas
    have h2 : IsEtaleSpaceHom (EtaleSiteHom.φ fZ) :=
      HodgeAtoms.Stack.etaleSiteHom_isEtale a.source.X a.sourceWhole.isDeligneMumford fZ
    have heq : AlgSpace.ofScheme.map h₁ =
        (ObjectProperty.homMk πZ.a : AlgSpace.ofScheme.obj πZ.U ⟶ Z_tr.V) ≫ EtaleSiteHom.φ fZ := by
      apply ObjectProperty.hom_ext
      exact hh₁_eq
    rw [heq]
    exact HodgeAtoms.Stack.isEtaleSpaceHom_comp _ _ h1 h2
  have : Etale h₁ := hh₁_etale
  have : IsLocallyNoetherian c₀.U := c₀.hLocallyNoetherian
  have : IsLocallyNoetherian πZ.U := LocallyOfFiniteType.isLocallyNoetherian h₁
  have hnorm_πZ : IsNormalScheme πZ.U := a.normal_etale_chart πZ.U
    ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map h₁)).vcomp c₀.p)
    (HodgeAtoms.Stack.compositionRepresentableEtale _ c₀.p
      ((isEtaleSpaceHom_iff _).1 ((HodgeAtoms.Stack.schemeYoneda_morphism_isEtale_iff c₀.U πZ.U h₁).mp inferInstance))
      c₀.hp)
  have hT_props := irreducible_component_open_integral πZ.U
    (fun x => ⟨hnorm_πZ.isDomain_stalk x, hnorm_πZ.isIntegrallyClosed_stalk x⟩)
    (irreducibleComponent r₁_pt) (irreducibleComponent_mem_irreducibleComponents r₁_pt)
  let V_T : πZ.U.Opens := ⟨irreducibleComponent r₁_pt, hT_props.1⟩
  let R' : Scheme.{u} := V_T.toScheme
  let j_T : R' ⟶ πZ.U := V_T.ι
  let r' : R' := ⟨r₁_pt, mem_irreducibleComponent⟩
  have hnorm_R' : IsNormalScheme R' := IsNormalScheme.opens V_T
  have : AlgebraicGeometry.IsReduced R' := by
    have : ∀ x : R', _root_.IsReduced (R'.presheaf.stalk x) := fun x => by
      have := hnorm_R'.isDomain_stalk x; infer_instance
    exact isReduced_of_isReduced_stalk R'
  have : IrreducibleSpace R' := by
    have hirr : IsIrreducible (irreducibleComponent r₁_pt) := isIrreducible_irreducibleComponent
    have hemb : Topology.IsOpenEmbedding (j_T : R' → πZ.U) :=
      V_T.isOpen.isOpenEmbedding_subtypeVal
    have hpre : IsPreirreducible (Set.univ : Set R') := by
      intro U₁ U₂ hU₁ hU₂ hne₁ hne₂
      have h1 : IsOpen (j_T '' U₁) := hemb.isOpenMap U₁ hU₁
      have h2 : IsOpen (j_T '' U₂) := hemb.isOpenMap U₂ hU₂
      have hm₁ : (irreducibleComponent r₁_pt ∩ j_T '' U₁).Nonempty := by
        obtain ⟨x, -, hx⟩ := hne₁; exact ⟨j_T x, x.2, ⟨x, hx, rfl⟩⟩
      have hm₂ : (irreducibleComponent r₁_pt ∩ j_T '' U₂).Nonempty := by
        obtain ⟨x, -, hx⟩ := hne₂; exact ⟨j_T x, x.2, ⟨x, hx, rfl⟩⟩
      obtain ⟨y, -, ⟨x₁, hx₁, hy₁⟩, ⟨x₂, hx₂, hy₂⟩⟩ :=
        hirr.isPreirreducible (j_T '' U₁) (j_T '' U₂) h1 h2 hm₁ hm₂
      have hx12 : x₁ = x₂ := hemb.injective (hy₁.trans hy₂.symm)
      exact ⟨x₁, trivial, hx₁, hx12 ▸ hx₂⟩
    exact { toPreirreducibleSpace := ⟨hpre⟩, toNonempty := ⟨r'⟩ }
  have hR'_int : AlgebraicGeometry.IsIntegral R' := isIntegral_of_irreducibleSpace_of_isReduced R'
  let φ_toZ : AlgSpace.ofScheme.obj R' ⟶ Z_tr.V := ObjectProperty.homMk (yoneda.map j_T ≫ πZ.a)
  have hφ_toZ_etale : IsEtaleSpaceHom φ_toZ :=
    HodgeAtoms.Stack.isEtaleSpaceHom_comp _ _
      ((HodgeAtoms.Stack.schemeYoneda_morphism_isEtale_iff πZ.U R' j_T).mp inferInstance)
      (HodgeAtoms.Stack.isEtaleSpaceHom_of_etaleAtlas _ πZ.isEtaleAtlas)
  let q_R' : StackInGroupoids.Hom (schemeStack R') a.source.X :=
    (HodgeAtoms.Stack.ofPresheafHom φ_toZ.hom).vcomp Z_tr.v
  have hq_R' : IsRepresentableWith (HoldsViaSome @Etale) q_R' :=
    HodgeAtoms.Stack.compositionRepresentableEtale _ Z_tr.v
      ((isEtaleSpaceHom_iff _).1 hφ_toZ_etale) Z_tr.isEtale
  let R'_et : AlgebraicSpaceEtaleObject S_pf := ⟨AlgSpace.ofScheme.obj R', q_R', hq_R'⟩
  let toZ : R'_et ⟶ Z_tr :=
    ⟨φ_toZ, @Iso.refl ((ofAlgSpace R'_et.V).toSchPseudofunctor ⟶ S_pf)
      Pseudofunctor.StrongTrans.homCategory R'_et.v⟩
  let toTriv : R'_et ⟶ locGen.X iZ := toZ ≫ gZ
  let eM : _root_.SheafOfModules.unit (OS.over R'_et) ≅ M.over R'_et :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit (OS.over R'_et)).symm ≪≫
      (TauCeti.SheafOfModules.overMapFreePUnitIso (R := OS) toTriv).symm ≪≫
      (_root_.SheafOfModules.overMap OS toTriv).mapIso (hlocInv.trivializationIso iZ) ≪≫
      (_root_.SheafOfModules.overFunctorMap OS toTriv).app M
  exact ⟨R', hR'_int, q_R', hq_R', ⟨eM⟩⟩


end HodgeAtoms.Stack
