module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.dmChartMap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.double
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair_restrict
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.unit
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.chart_sections_of_basis
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.lisse_affine_chart_site
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
universe u
namespace HodgeAtoms

unseal dmModulePullback in
set_option backward.isDefEq.respectTransparency false in
/-- Compare the sections of a quasi-coherent pullback at an affine test object
to the sections obtained by pulling back twice on the chart schemes. -/
theorem dm_chart_pullback_equiv {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
    [IsAffine c.source.U] [IsAffine c.target.U] (T : c.site) [IsAffine T.U]
    (D : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hD : D.IsQuasicoherent) (P : c.target.U.Modules) [P.IsQuasicoherent]
    (hP : ((Scheme.Modules.pullback c.schemeMap).obj P).IsQuasicoherent)
    (E : D.val.obj (op c.target.object) ≃+ Γ(P, ⊤))
    (hE : ∀ a z, E (dmChartFunction c.target a • z) = a • E z)
    {I : Type u} (s : I → Γ(P, ⊤)) (hs : Submodule.span Γ(c.target.U, ⊤) (Set.range s) = ⊤) :
    let A := (chartRealizationStructureRingPresheaf (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙
      forget₂ CommRingCat RingCat).obj (op T)
    let M := (relativeChartRestriction c.source.object).obj ((dmModulePullback i hX hF).obj D)
    let N := etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
      ((Scheme.Modules.pullback c.schemeMap).obj P) hP
    let x : I → M.val.obj (op T) := fun b =>
      dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF (dmChartRestrictedSquare c T))
        (((dmModulePullbackAdj i hX hF).unit.app D).val.app (op c.target.object) (E.symm (s b)))
    Submodule.span A (Set.range x) = ⊤ ∧
    ∃ e : M.val.obj (op T) ≃ₗ[A] N.val.obj (op T), ∀ b, e (x b) =
      ULift.up ((dmChartMap c T).pullbackSections _ ⊤ (c.schemeMap.pullbackSections P ⊤ (s b))) := by
  let W := c.target.object
  let V := c.inStack T
  let a := dmChartRestrictedSquare c T
  let k := dmChartMap c T
  let j := c.schemeMap
  let B := (Scheme.Modules.pullback j).obj P
  let M := (relativeChartRestriction c.source.object).obj ((dmModulePullback i hX hF).obj D)
  let N := etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom B hP
  let eV : V.V.obj ≅ yoneda.obj T.U :=
    ⟨T.chart.hom.hom, T.chart.inv.hom, congrArg InducedCategory.Hom.hom T.chart.hom_inv_id,
      by exact congrArg (fun φ : AlgSpace.ofScheme.obj T.U ⟶ AlgSpace.ofScheme.obj T.U => φ.hom) T.chart.inv_hom_id⟩
  let eW : W.V.obj ≅ yoneda.obj c.target.U :=
    ⟨c.target.chart.hom.hom, c.target.chart.inv.hom,
      congrArg InducedCategory.Hom.hom c.target.chart.hom_inv_id,
      by exact congrArg (fun φ : AlgSpace.ofScheme.obj c.target.U ⟶ AlgSpace.ofScheme.obj c.target.U => φ.hom) c.target.chart.inv_hom_id⟩
  let σ := (globalFunctionsEquivOfIso eV).symm
  let τ := (globalFunctionsEquivOfIso eW).symm
  have hw : yoneda.map (k ≫ j) = eV.inv ≫ a.1.hom ≫ eW.hom := by
    let π := 𝟙 W
    have ha : ((sectionPairFunctor i hX hF).map π).hom.app (op V) a = a := by
      rw [show π = 𝟙 W from rfl, CategoryTheory.Functor.map_id]
      rfl
    have w := dmChartPairMap_comp_eq c T c.target π a ha
    have hid : dmEtaleChartMap (Z := X) (W := c.target) (W' := c.target) π = 𝟙 c.target.U := by
      apply AlgSpace.ofScheme.map_injective
      rw [dmEtaleChartMap_def, Functor.map_preimage, CategoryTheory.Functor.map_id]
      change c.target.chart.inv ≫ 𝟙 _ ≫ c.target.chart.hom = _
      rw [Category.id_comp, Iso.inv_hom_id]
    rw [hid, Category.comp_id, dmChartPairMap_def] at w
    exact (congrArg yoneda.map w.symm).trans (relativeChartMap_yonedaMap i hF hX
      ⟨V, T.U, T.chart⟩ c.target a)
  have hσ : ∀ r, globalFunctionsMap a.1.hom (τ r) = σ (k.appTop (j.appTop r)) := by
    intro r
    apply (globalFunctionsEquivOfIso eV).injective
    refine (globalFunctionsEquivOfIso_naturality eV eW a.1.hom (k ≫ j) hw (τ r)).trans ?_
    unfold τ σ
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, Scheme.Hom.comp_appTop]
    rfl
  have hτ : ∀ r, chartRingSection X W (τ r) = dmChartFunction c.target r := by
    intro r
    rw [chartRingSection_eq, dmChartFunction_def]
    refine congrArg _ ((globalFunctionsEquivOfIso eW).injective ?_)
    unfold τ
    rw [RingEquiv.apply_symm_apply, globalFunctionsEquivOfIso_apply]
    change r = representedGlobalSectionsEvaluation c.target.U (globalFunctionsMap eW.inv
      (globalFunctionsMap eW.hom ((representedGlobalSectionsEvaluation c.target.U).symm r)))
    rw [globalFunctionsMap_comp_apply, eW.inv_hom_id, globalFunctionsMap_id_apply,
      RingEquiv.apply_symm_apply]
  let f : Γ(P, ⊤) → M.val.obj (op T) :=
    fun z => etaleSectionPullbackPub i hX hF D W V a (E.symm z)
  have hf : ∀ z, f z = dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF a)
      (((dmModulePullbackAdj i hX hF).unit.app D).val.app (op W) (E.symm z)) := by
    exact fun z => (dmEvaluateDirectImage_unit_sectionPair i hX hF D W V a (E.symm z)).symm
  let v : Γ((Scheme.Modules.pullback k).obj B, ⊤) ≃+ N.val.obj (op T) :=
    { toFun := ULift.up, invFun := ULift.down, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
  have hfun : (fun b => dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF a)
      (((dmModulePullbackAdj i hX hF).unit.app D).val.app (op W) (E.symm (s b)))) =
      fun b => f (s b) := funext fun b => (hf _).symm
  suffices h : Submodule.span (globalFunctions V.V.obj) (Set.range fun b => f (s b)) = ⊤ ∧
      ∃ e : M.val.obj (op T) ≃ₗ[globalFunctions V.V.obj] N.val.obj (op T), ∀ b, e (f (s b)) =
        v (k.pullbackSections B ⊤ (j.pullbackSections P ⊤ (s b))) by
    obtain ⟨hspan, e, he⟩ := h
    refine ⟨?_, e, fun b => ?_⟩
    · exact (congrArg (fun u : I → M.val.obj (op T) =>
        Submodule.span (globalFunctions V.V.obj) (Set.range u)) hfun).trans hspan
    · exact (congrArg e (congrFun hfun b)).trans (he b)
  refine affine_double_pullback_equiv j k P σ.toRingHom σ.surjective f ?_ ?_ ?_ v ?_ s hs
  · intro x y
    unfold f
    rw [map_add, etaleSectionPullbackPub_add]
  · intro r z
    have hz : E.symm (r • z) = chartRingSection X W (τ r) • E.symm z := by
      apply E.injective
      rw [hτ, hE, E.apply_symm_apply, E.apply_symm_apply]
    unfold f
    rw [hz, etaleSectionPullbackPub_smul, hσ, chartRingSection_eq]
    rfl
  · intro Q _ _ l hadd hsm
    have hl : ∀ (r : globalFunctions W.V.obj) z,
        l (E (chartRingSection X W r • z)) = globalFunctionsMap a.1.hom r • l (E z) := by
      intro r z
      obtain ⟨r, rfl⟩ := τ.surjective r
      rw [hτ, hE, hsm, hσ]
      rfl
    obtain ⟨L, ⟨ha, hb, hc⟩, hu⟩ := etaleSectionPullback_existsUnique i hX hF D hD W
      ⟨c.target.U, inferInstance, ⟨c.target.chart⟩⟩ V ⟨T.U, inferInstance, ⟨T.chart⟩⟩ a Q
      (fun z => l (E z)) (fun x y => (congrArg l (map_add E x y)).trans (hadd _ _)) hl
    let L' : M.val.obj (op T) →ₗ[globalFunctions V.V.obj] Q :=
      { toFun := L, map_add' := ha
        map_smul' := fun r z => by
          have h := hb r z
          rw [chartRingSection_eq] at h
          exact h }
    refine ⟨L', fun z => (hc (E.symm z)).trans (congrArg l (E.apply_symm_apply z)), ?_⟩
    intro L'' hL
    have heq : (fun z => L'' z) = L := by
      refine hu _ ⟨map_add L'', ?_, ?_⟩
      · intro r z
        rw [chartRingSection_eq]
        exact L''.map_smul r z
      · intro z
        have h := hL (E z)
        unfold f at h
        rw [E.symm_apply_apply] at h
        exact h
    exact LinearMap.ext (fun z => congrFun heq z)
  · intro r z
    apply ULift.down_injective
    have h := etaleModuleRealization_smul_down c.source.object.V c.source.U c.source.chart.hom
      B hP T (σ r) (v z)
    have hr : representedGlobalSectionsEvaluation T.U (globalFunctionsMap T.chart.inv.hom (σ r)) = r :=
      (globalFunctionsEquivOfIso_apply eV _).symm.trans ((globalFunctionsEquivOfIso eV).apply_symm_apply r)
    rw [hr] at h
    exact h.symm

end HodgeAtoms
