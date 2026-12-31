module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
import StacksFrontier.AlgebraicGeometry.Crystalline.SheafComparison
import StacksFrontier.AlgebraicGeometry.Spaces.SheafOfDifferentialsBaseChange
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_canonical_chart_arrow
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

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Sections of the stack differential module at a chart over an affine open of
the base identify with ordinary scheme differentials, compatibly with d. -/
theorem dmDifferential_chart_sections {X : StackInGroupoids.{u}} {S : Scheme.{u}}
    (p : StackInGroupoids.Hom X (schemeStack S)) (hX : IsDeligneMumford X)
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    {R : Type u} [CommRing R] [W.U.Over (Spec (CommRingCat.of R))]
    (j : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion j]
    (hj : (W.U ↘ Spec (CommRingCat.of R)) ≫ j = schemeChartToBase W p) :
    let Ω := sheafDifferentialPair
      (inducedEtaleRingedToposMorphism p (schemeStack_isDeligneMumford S) hX).structureMap
    ∃ e : Ω.1.val.obj (op W.object) ≃+ Γ(W.U.relativeDifferentials R, ⊤),
      (∀ r m, e (dmChartFunction W r • m) = r • e m) ∧
      ∀ b, e (Ω.2.d (dmChartFunction W b)) = (W.U.universalDerivation R).d (X := op ⊤) b := by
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
  let V := identityChart W.object.V
  let a := sliceChartArrow hX W.object V
  have : IsIso a.φ := by
    change IsIso (sliceMap (identityChart W.object.V))
    rw [identityChart_eq]
    exact inferInstanceAs (IsIso (𝟙 W.object.V))
  have : IsIso a := etaleSiteHom_isIso_of_underlying_isIso a
  let T : c.site := ⟨V, W.U, asIso a.φ ≪≫ W.chart⟩
  let U : SchemeChartEtaleObjectData X.toSchPseudofunctor :=
    ⟨(relativeChartSiteFunctor W.object).obj T, W.U, T.chart⟩
  let k := schemeChartToBase T (ofPresheafHom W.chart.hom.hom)
  have hφ : T.chart.inv ≫ a.φ ≫ W.chart.hom = 𝟙 (AlgSpace.ofScheme.obj W.U) :=
    T.chart.inv_hom_id
  have hk : k = 𝟙 W.U := by
    apply AlgSpace.ofScheme.map_injective
    rw [CategoryTheory.Functor.map_id]
    refine (ofScheme_map_schemeChartToBase T W.chart.hom).trans ?_
    convert hφ using 1
    apply congrArg (T.chart.inv ≫ ·)
    apply congrArg (· ≫ W.chart.hom)
    apply ObjectProperty.hom_ext
    ext K x
    rfl
  have hu : dmEtaleChartMap (Z := X) (W := W) (W' := U) a = 𝟙 W.U := by
    apply AlgSpace.ofScheme.map_injective
    rw [dmEtaleChartMap_def, Functor.map_preimage, CategoryTheory.Functor.map_id]
    exact hφ
  have : Etale k := schemeChartToBase_etale W.chart T
  obtain ⟨e, he⟩ := etaleDifferentialPair_chartComparison_exists c
  let b := (schemeDifferentialPair_etaleComparison c.schemeMap (k ≫ c.schemeMap) k
    (𝟙 B) (Category.comp_id _).symm).exists.choose
  obtain ⟨v, hv⟩ := schemeDifferentialPair_overSpec_iso_relativeDifferentials W.U
    (k ≫ c.schemeMap) (by rw [hk, Category.id_comp, hc])
  let w := b ≪≫ v
  let L := (relativeChartRestriction W.object).obj Ω.1
  let f : Ω.1.val.obj (op W.object) → L.val.obj (op T) := fun m => Ω.1.val.map a.op m
  let g := e.hom.val.app (op T)
  let d : c.ordinaryModule.val.obj (op T) → Γ(W.U.relativeDifferentials R, ⊤) :=
    fun z => Scheme.Modules.Hom.app w.hom ⊤ z.down
  have hf : Function.Bijective f := by
    exact Stacks.PresheafOfModules.bijective_map_of_isIso Ω.1.val a.op
  have hg : Function.Bijective g := by
    exact Stacks.SheafOfModules.bijective_app_of_isIso e.hom (op T)
  have hd : Function.Bijective d := by
    have := (Scheme.Modules.Hom.isIso_iff_isIso_app.mp w.isIso_hom) ⊤
    exact (ConcreteCategory.bijective_of_isIso (Scheme.Modules.Hom.app w.hom ⊤)).comp Equiv.ulift.bijective
  let E : Ω.1.val.obj (op W.object) ≃+ Γ(W.U.relativeDifferentials R, ⊤) :=
    { Equiv.ofBijective (d ∘ g ∘ f) (hd.comp (hg.comp hf)) with
      map_add' := fun x y => by
        change d (g (Ω.1.val.map a.op (x + y))) = _
        rw [map_add, map_add]
        exact map_add (Scheme.Modules.Hom.app w.hom ⊤).hom _ _ }
  let t := fun x => globalFunctionsMap T.chart.hom.hom ((representedGlobalSectionsEvaluation W.U).symm x)
  have ht : ∀ x, representedGlobalSectionsEvaluation W.U (globalFunctionsMap T.chart.inv.hom (t x)) = x := by
    intro x
    unfold t
    rw [globalFunctionsMap_comp_apply, show T.chart.inv.hom ≫ T.chart.hom.hom = 𝟙 _ from
      congrArg (fun φ : AlgSpace.ofScheme.obj W.U ⟶ AlgSpace.ofScheme.obj W.U => φ.hom) T.chart.inv_hom_id, globalFunctionsMap_id_apply,
      RingEquiv.apply_symm_apply]
  have hfun : ∀ x, (structureSheafCommRing X.toSchPseudofunctor).obj.map a.op
      (dmChartFunction W x) = (toSheafify _ (structurePresheaf X.toSchPseudofunctor)).app
        (op ((relativeChartSiteFunctor W.object).obj T)) (t x) := by
    intro x
    refine (dmChartFunction_map (Z := X) (W := W) (W' := U) a x).trans ?_
    rw [hu, Scheme.Hom.id_appTop, dmChartFunction_def]
    rfl
  refine ⟨E, ?_, ?_⟩
  · intro x m
    have hfm : f (dmChartFunction W x • m) =
        (show (chartRealizationStructureRingPresheaf (ofAlgSpace W.object.V).toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat).obj (op T) from t x) • f m := by
      refine (PresheafOfModules.map_smul Ω.1.val a.op _ _).trans ?_
      exact congrArg (fun z => z • Ω.1.val.map a.op m) (hfun x)
    change d (g (f _)) = x • d (g (f m))
    rw [hfm, map_smul]
    have h := etaleModuleRealization_smul_down W.object.V W.U W.chart.hom
      (schemeDifferentialPair c.schemeMap).1 (schemeDifferentialPair_isQuasicoherent _) T
      (t x) (g (f m))
    exact (congrArg (Scheme.Modules.Hom.app w.hom ⊤) h).trans ((Scheme.Modules.Hom.app_smul w.hom _ _).trans
      (congrArg (fun z => z • d (g (f m))) (ht x)))
  · intro x
    have hx : g (f (Ω.2.d (dmChartFunction W x))) =
        ordinaryChartDerivationValue W.chart c.schemeMap T (schemeChartToBase_etale W.chart T) (t x) := by
      have hder : f (Ω.2.d (dmChartFunction W x)) =
          Ω.2.d (X := op U.object) ((toSheafify _ (structurePresheaf X.toSchPseudofunctor)).app
            (op U.object) (t x)) :=
        (Ω.2.d_map a.op (dmChartFunction W x)).symm.trans
          (congrArg (Ω.2.d (X := op U.object)) (hfun x))
      exact (congrArg g hder).trans (he T (t x))
    change d (g (f _)) = _
    rw [hx, ordinaryChartDerivationValue_def]
    let z := (schemeDifferentialPair (k ≫ c.schemeMap)).2.d (X := op ⊤) x
    change Scheme.Modules.Hom.app v.hom ⊤ (Scheme.Modules.Hom.app b.hom ⊤ (Scheme.Modules.Hom.app b.inv ⊤ ((schemeDifferentialPair
      (k ≫ c.schemeMap)).2.d (X := op ⊤) (representedGlobalSectionsEvaluation W.U
        (globalFunctionsMap T.chart.inv.hom (t x)))))) = _
    rw [ht]
    have hinv : Scheme.Modules.Hom.app b.hom ⊤ (Scheme.Modules.Hom.app b.inv ⊤ z) = z := by
      exact congrArg (fun m => Scheme.Modules.Hom.app m ⊤ z) b.inv_hom_id
    exact (congrArg (Scheme.Modules.Hom.app v.hom ⊤) hinv).trans (hv (op ⊤) x)

end HodgeAtoms
