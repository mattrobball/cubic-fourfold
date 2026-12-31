module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_canonical_chart_arrow
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.affine_flat
import StacksFrontier.AlgebraicGeometry.Crystalline.SheafComparison
import StacksFrontier.AlgebraicGeometry.Spaces.SheafOfDifferentialsBaseChange
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.lift_change.chart_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api

public section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

universe u

namespace HodgeAtoms

local notation3 "Site(" X ")" => InducedCategory
  (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => B.object)

set_option backward.isDefEq.respectTransparency false in
/-- An étale scheme `T` over a chart `W` maps to `W` by the map of chart schemes. -/
theorem dmEtaleChartMap_sliceChartArrow {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor) (T : Site(W.object.V)) :
    dmEtaleChartMap (Z := X) (W := W)
        (W' := ⟨(relativeChartSiteFunctor W.object).obj T, T.U, T.chart⟩)
        (sliceChartArrow hX W.object T.object) =
      schemeChartToBase T (ofPresheafHom W.chart.hom.hom) := by
  apply AlgSpace.ofScheme.map_injective
  rw [dmEtaleChartMap_def, Functor.map_preimage]
  refine Eq.trans ?_ (ofScheme_map_schemeChartToBase T W.chart.hom).symm
  apply congrArg (T.chart.inv ≫ ·)
  apply congrArg (· ≫ W.chart.hom)
  apply ObjectProperty.hom_ext
  ext K x
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Over a chart `W` of `X` lying over an affine open `Spec R` of `S`, the sheaf `Ω_{X/S}` is the
étale realization of `Ω_{W/R}`, and `d` of a pulled-back function is the pullback of its `d`. -/
theorem exists_dmBaseDifferentials_chartIso {X : StackInGroupoids.{u}} {S : Scheme.{u}}
    (p : StackInGroupoids.Hom X (schemeStack S)) (hX : IsDeligneMumford X)
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    {R : Type u} [CommRing R] [W.U.Over (Spec (CommRingCat.of R))]
    (j : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion j]
    (hj : (W.U ↘ Spec (CommRingCat.of R)) ≫ j = schemeChartToBase W p)
    (hN : (W.U.relativeDifferentials R).IsQuasicoherent) :
    let Ω := sheafDifferentialPair
      (inducedEtaleRingedToposMorphism p (schemeStack_isDeligneMumford S) hX).structureMap
    ∃ e : (relativeChartRestriction W.object).obj Ω.1 ≅
        etaleModuleRealization W.object.V W.U W.chart.hom (W.U.relativeDifferentials R) hN,
      ∀ (T : Site(W.object.V)) (b : Γ(W.U, ⊤)),
        e.hom.val.app (op T) (Ω.2.d (X := op ((relativeChartSiteFunctor W.object).obj T))
            (dmChartFunction ⟨(relativeChartSiteFunctor W.object).obj T, T.U, T.chart⟩
              ((schemeChartToBase T (ofPresheafHom W.chart.hom.hom)).appTop b))) =
          ULift.up ((schemeChartToBase T (ofPresheafHom W.chart.hom.hom)).pullbackSections _ ⊤
            ((W.U.universalDerivation R).d (X := op ⊤) b)) := by
  let Ω := sheafDifferentialPair
    (inducedEtaleRingedToposMorphism p (schemeStack_isDeligneMumford S) hX).structureMap
  let B := Spec (CommRingCat.of R)
  let q := W.U ↘ B
  let Z : SchemeChartEtaleObjectData (schemeStack S).toSchPseudofunctor :=
    ⟨⟨AlgSpace.ofScheme.obj B, Pseudofunctor.ofPresheafMap (yoneda.map j),
      isRepresentableEtale_of_presheaf (W := AlgSpace.ofScheme.obj S) (yoneda.map j)
        (MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance)⟩,
      B, Iso.refl _⟩
  let φ := W.chart.hom ≫ AlgSpace.ofScheme.map q
  let l := Pseudofunctor.StrongTrans.vcomp (ofPresheafHom φ.hom) Z.object.v
  let r := Pseudofunctor.StrongTrans.vcomp W.object.v p
  have hl : homOfStrongTrans (X := W.object.V.obj) (Y := yoneda.obj S) l =
      homOfStrongTrans r := by
    apply (cancel_epi W.chart.inv.hom).mp
    have h : yoneda.map (q ≫ j) =
        W.chart.inv.hom ≫ homOfStrongTrans (X := W.object.V.obj) (Y := yoneda.obj S) r := by
      rw [hj]
      unfold schemeChartToBase
      rw [Functor.map_preimage]
      ext K x
      rfl
    rw [← h, Functor.map_comp]
    change W.chart.inv.hom ≫ W.chart.hom.hom ≫ yoneda.map q ≫ yoneda.map j = _
    rw [← Category.assoc, show W.chart.inv.hom ≫ W.chart.hom.hom = 𝟙 _ from
      congrArg InducedCategory.Hom.hom W.chart.inv_hom_id, Category.id_comp]
  let c : RelativeDifferentialChart (f := p) (hX := hX) (hY := schemeStack_isDeligneMumford S) :=
    ⟨W, Z, φ, (mapNatTransHomOfStrongTransIso l).symm ≪≫
      eqToIso (congrArg (fun t => Pseudofunctor.ofPresheafMap t) hl) ≪≫
        mapNatTransHomOfStrongTransIso r⟩
  have hc : c.schemeMap = q := by
    apply yoneda.map_injective
    rw [RelativeDifferentialChart.schemeMap, relativeChartMap_yonedaMap]
    change W.chart.inv.hom ≫ (W.chart.hom.hom ≫ yoneda.map q) ≫ 𝟙 _ = _
    rw [Category.comp_id, ← Category.assoc, show W.chart.inv.hom ≫ W.chart.hom.hom = 𝟙 _ from
      congrArg InducedCategory.Hom.hom W.chart.inv_hom_id, Category.id_comp]
  obtain ⟨e, he⟩ := etaleDifferentialPair_chartComparison_exists c
  obtain ⟨v, hv⟩ := schemeDifferentialPair_overSpec_iso_relativeDifferentials W.U c.schemeMap hc
  let hP := schemeDifferentialPair_isQuasicoherent c.schemeMap
  let V : etaleModuleRealization W.object.V W.U W.chart.hom (schemeDifferentialPair c.schemeMap).1
      hP ≅ etaleModuleRealization W.object.V W.U W.chart.hom (W.U.relativeDifferentials R) hN :=
    { hom := etaleModuleRealizationMap _ _ _ hP hN v.hom
      inv := etaleModuleRealizationMap _ _ _ hN hP v.inv
      hom_inv_id := by
        rw [← etaleModuleRealizationMap_comp, Iso.hom_inv_id, etaleModuleRealizationMap_id]
      inv_hom_id := by
        rw [← etaleModuleRealizationMap_comp, Iso.inv_hom_id, etaleModuleRealizationMap_id] }
  refine ⟨e ≪≫ V, fun T b => ?_⟩
  let k := schemeChartToBase T (ofPresheafHom W.chart.hom.hom)
  have hk : Etale k := schemeChartToBase_etale W.chart T
  let a := globalFunctionsMap T.chart.hom.hom
    ((representedGlobalSectionsEvaluation T.U).symm (k.appTop b))
  have ha : representedGlobalSectionsEvaluation T.U (globalFunctionsMap T.chart.inv.hom a) =
      k.appTop b := by
    unfold a
    rw [globalFunctionsMap_comp_apply, show T.chart.inv.hom ≫ T.chart.hom.hom = 𝟙 _ from
      congrArg (fun φ : AlgSpace.ofScheme.obj T.U ⟶ AlgSpace.ofScheme.obj T.U => φ.hom)
        T.chart.inv_hom_id, globalFunctionsMap_id_apply, RingEquiv.apply_symm_apply]
  have h1 : e.hom.val.app (op T) (Ω.2.d (X := op ((relativeChartSiteFunctor W.object).obj T))
      (dmChartFunction ⟨(relativeChartSiteFunctor W.object).obj T, T.U, T.chart⟩
        (k.appTop b))) =
      ULift.up (k.pullbackSections _ ⊤
        ((schemeDifferentialPair c.schemeMap).2.d (X := op ⊤) b)) := by
    rw [dmChartFunction_def]
    refine (he T a).trans ?_
    rw [ordinaryChartDerivationValue_def]
    apply ULift.down_injective
    let E := (schemeDifferentialPair_etaleComparison c.schemeMap (k ≫ c.schemeMap) k
      (𝟙 c.target.U) (Category.comp_id _).symm).exists.choose
    have hE := (schemeDifferentialPair_etaleComparison c.schemeMap (k ≫ c.schemeMap) k
      (𝟙 c.target.U) (Category.comp_id _).symm).exists.choose_spec ⊤ b
    rw [Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply] at hE
    change Scheme.Modules.Hom.app E.inv ⊤ ((schemeDifferentialPair (k ≫ c.schemeMap)).2.d
      (X := op ⊤) (representedGlobalSectionsEvaluation T.U
        (globalFunctionsMap T.chart.inv.hom a))) = _
    rw [ha]
    refine (congrArg (Scheme.Modules.Hom.app E.inv ⊤) hE.symm).trans ?_
    exact congrArg (fun m => Scheme.Modules.Hom.app m ⊤ (k.pullbackSections _ ⊤
      ((schemeDifferentialPair c.schemeMap).2.d (X := op ⊤) b))) E.hom_inv_id
  change V.hom.val.app (op T) (e.hom.val.app (op T) _) = _
  refine (congrArg (V.hom.val.app (op T)) h1).trans ?_
  apply ULift.down_injective
  refine (etaleModuleRealizationMap_app_down _ _ _ hP hN v.hom T _).trans ?_
  exact (k.pullbackSections_naturality _ ⊤ v.hom _).trans
    (congrArg (k.pullbackSections _ ⊤) (hv (op ⊤) b))

end HodgeAtoms
