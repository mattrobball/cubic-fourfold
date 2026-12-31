module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph_closure
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.inverse_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair_ops
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.open_charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.scheme_side
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_differential_nat_on_classes
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.scheme_conormal_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.scheme_conormal_lift_api.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_scheme_map_etale

/-!
# Every section of the restricted conormal module is locally matched by a conormal section

A section of the conormal module is locally the class of a function pulled back from a chart of the
target. That function vanishes on the source, so near the image it is a function of the ideal sheaf,
and its conormal section matches the class.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

variable {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
  {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}

local notation "Chart" => RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)

local notation3 (prettyPrint := false) "Mc " c:max =>
  CategoryTheory.Functor.obj
    (relativeChartRestriction (RelativeDifferentialChart.source c).object)
    (dmConormalModule i hX hF)

local notation3 (prettyPrint := false) "Nc " c:max =>
  etaleModuleRealization (RelativeDifferentialChart.source c).object.V
    (RelativeDifferentialChart.source c).U (RelativeDifferentialChart.source c).chart.hom
    (Scheme.Hom.conormal (RelativeDifferentialChart.schemeMap c)).obj
    (conormalSheaf_isQuasicoherent (RelativeDifferentialChart.schemeMap c))

local notation3 (prettyPrint := false) "fb(" W ", " ρ ", " j ") " s:max =>
  (show Γ(W, ⊤) from Scheme.Modules.Hom.app
    (CategoryStruct.comp
      (CategoryTheory.Functor.map (Scheme.Modules.pullback ρ)
        (Scheme.IdealSheafData.sheafι (Scheme.Hom.ker j)))
      (Iso.hom (Scheme.Modules.pullbackObjUnitIso ρ))) ⊤ s)

local notation3 (prettyPrint := false) "cs(" t ", " ρ ", " q ", " j ", " w ") " s:max =>
  Scheme.Modules.Hom.app
    (CategoryTheory.Functor.map (Scheme.Modules.pullback q)
      (Iso.inv (Scheme.Hom.conormalObjIsoPullbackKer j))) ⊤
    (Scheme.Modules.Hom.app
      (schemeModulePullbackSquare t ρ q j w (Scheme.IdealSheafData.sheaf (Scheme.Hom.ker j))) ⊤
      (Scheme.Hom.pullbackSections t
        (CategoryTheory.Functor.obj (Scheme.Modules.pullback ρ)
          (Scheme.IdealSheafData.sheaf (Scheme.Hom.ker j))) ⊤ s))

/-- The class of a kernel section which is pulled back from a function on a chart of the target is
matched by a conormal section. -/
theorem exists_isDmConormalLocalPair_of_pulledBack (c : Chart) [IsClosedImmersion c.schemeMap]
    (T : c.site) (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (π : W.object ⟶ c.target.object)
    (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op (c.inStack T)))
    (ha : ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T)) a =
      dmChartRestrictedSquare c T)
    (b : Γ(W.U, ⊤))
    (x : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op (c.inStack T)))
    (hx : dmConormalKernelInclusion i hX hF _ x =
      dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a) (dmChartFunction W b)) :
    ∃ m : Γ((Scheme.Modules.pullback (dmChartMap c T)).obj c.schemeMap.conormal.obj, ⊤),
      IsDmConormalLocalPair c T (dmConormalClass i hX hF _ x) m := by
  have w := dmChartPairMap_comp_eq c T W π a ha
  have hb : (dmChartPairMap c T W a).appTop b = 0 := by
    obtain ⟨j, hj, hk⟩ := dmConormalKernelInclusion_spec i hX hF
    have h0 := (hk (op (c.inStack T))).2.1 x
    rw [hj, hx, dmConormalPulledBackFunction_def] at h0
    have h1 := (dmStructureMap_chartFunction i hX hF ⟨c.inStack T, T.U, T.chart⟩ W a b).symm.trans
      h0
    rw [← dmChartPairMap_def c T W a] at h1
    obtain ⟨ρ, hρ⟩ := exists_dmChartFunction_equiv (Z := F) ⟨c.inStack T, T.U, T.chart⟩
    rw [hρ] at h1
    exact ρ.injective (h1.trans (map_zero ρ).symm)
  have : Etale (dmEtaleChartMap π) := by
    rw [dmEtaleChartMap_def]
    have h : AlgSpace.ofScheme.preimage (W.chart.inv ≫ π.φ ≫ c.target.chart.hom) =
        yoneda.preimage (W.chart.inv.hom ≫ π.φ.hom ≫ c.target.chart.hom.hom) := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage]
      exact congrArg (fun f => f.hom) (AlgSpace.ofScheme.map_preimage _)
    rw [h]
    exact affineEtaleObject_hom_etale _ W.chart c.target.chart π
  have : Etale (dmChartMap c T) := schemeChartToBase_etale c.source.chart T
  obtain ⟨W₁, hmem, s, hs⟩ := schemeConormal_lift (j := c.schemeMap) (π := dmEtaleChartMap π)
    (t := dmChartPairMap c T W a) (q := dmChartMap c T) w b hb
  rw [schemeConormalBeta_apply] at hs
  obtain ⟨W', π', e, hπ', hlift⟩ := exists_dmChart_over hX W W₁.ι
  have hrange : Set.range (dmChartPairMap c T W a) ⊆ Set.range W₁.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    exact hmem z
  let t₁ : T.U ⟶ W₁.toScheme := IsOpenImmersion.lift W₁.ι (dmChartPairMap c T W a) hrange
  have ht₁ : t₁ ≫ W₁.ι = dmChartPairMap c T W a := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨a', ha'π, ha'map⟩ := hlift i hF ⟨c.inStack T, T.U, T.chart⟩ a t₁
    (ht₁.trans (dmChartPairMap_def c T W a))
  have ha'' : ((sectionPairFunctor i hX hF).map (π' ≫ π)).hom.app (op (c.inStack T)) a' =
      dmChartRestrictedSquare c T := by
    rw [CategoryTheory.Functor.map_comp]
    change ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T))
      (((sectionPairFunctor i hX hF).map π').hom.app (op (c.inStack T)) a') = _
    rw [ha'π]
    exact ha
  have hρ : e.hom ≫ W₁.ι ≫ dmEtaleChartMap π = dmEtaleChartMap (π' ≫ π) := by
    rw [dmEtaleChartMap_comp, hπ', Category.assoc]
  have main : ∀ (r : W'.U ⟶ c.target.U) (_ : e.hom ≫ W₁.ι ≫ dmEtaleChartMap π = r),
      ∃ s' : Γ((Scheme.Modules.pullback r).obj c.schemeMap.ker.sheaf, ⊤),
        fb(W'.U, r, c.schemeMap) s' = (dmEtaleChartMap π').appTop b := by
    intro r hr
    subst hr
    have w2 : (t₁ ≫ e.inv) ≫ e.hom ≫ W₁.ι ≫ dmEtaleChartMap π =
        dmChartMap c T ≫ c.schemeMap := by
      rw [Category.assoc, e.inv_hom_id_assoc, ← Category.assoc, ht₁, w]
    have w1 : ((t₁ ≫ e.inv) ≫ e.hom) ≫ W₁.ι ≫ dmEtaleChartMap π =
        dmChartMap c T ≫ c.schemeMap := by
      rw [Category.assoc]
      exact w2
    obtain ⟨s', hs1, -⟩ := exists_conormalSection_refine c.schemeMap (W₁.ι ≫ dmEtaleChartMap π)
      (dmChartMap c T) e.hom (t₁ ≫ e.inv) w2 w1 s
    refine ⟨s', hs1.trans ?_⟩
    rw [hπ', Scheme.Hom.comp_appTop]
    exact congrArg e.hom.appTop hs
  obtain ⟨s', hs'⟩ := main _ hρ
  have hpt : dmSectionPairPoint i hX hF a =
      ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.map
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
          (yoneda.map π'))).hom.app (op (c.inStack T)) (dmSectionPairPoint i hX hF a') := by
    rw [← ha'π]
    exact (dmSectionPairPoint_map i hX hF π' a').symm
  have hx' : dmConormalKernelInclusion i hX hF _ x =
      dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a')
        (dmChartFunction W' (fb(W'.U, dmEtaleChartMap (π' ≫ π), c.schemeMap) s')) := by
    rw [hx, dmConormalPulledBackFunction_def, dmConormalPulledBackFunction_def, hs',
      ← dmChartFunction_map]
    have h := pulledBackRingSections_restrict
      (inducedEtaleRingedToposMorphism i hX hF).geometric
      (structureSheafCommRing X.toSchPseudofunctor) π' (𝟙 (c.inStack T))
      (dmSectionPairPoint i hX hF a) (dmSectionPairPoint i hX hF a')
      (by rw [op_id, CategoryTheory.Functor.map_id]; exact hpt) (dmChartFunction W b)
    rw [op_id, CategoryTheory.Functor.map_id] at h
    exact h
  have w' := dmChartPairMap_comp_eq c T W' (π' ≫ π) a' ha''
  exact ⟨cs(dmChartPairMap c T W' a', dmEtaleChartMap (π' ≫ π), dmChartMap c T, c.schemeMap,
    w') s', (isDmConormalLocalPair_iff c T _ _).mpr
      ⟨W', π' ≫ π, a', s', x, ha'', hx', rfl, fun _ => rfl⟩⟩

/-- Every section of the restricted conormal module is locally matched by a conormal section. -/
theorem exists_isDmConormalGraph_module (c : Chart) [IsClosedImmersion c.schemeMap]
    (hi : Stack.IsClosedImmersion i) (T : c.site) (y : (Mc c).val.obj (op T)) :
    ∃ S ∈ schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor T,
      ∀ ⦃T' : c.site⦄ (g : T' ⟶ T), S g →
        ∃ n : (Nc c).val.obj (op T'), IsDmConormalGraph c T' ((Mc c).val.map g.op y) n := by
  have hcomp : ∀ {A B C : c.site} (f : A ⟶ B) (g : B ⟶ C) (z : (Mc c).val.obj (op C)),
      (Mc c).val.map (f ≫ g).op z = (Mc c).val.map f.op ((Mc c).val.map g.op z) :=
    fun f g z => PresheafOfModules.map_comp_apply (Mc c).val g.op f.op z
  have local' : ∀ (U : c.site) (z : (Mc c).val.obj (op U)) (S : Sieve U),
      S ∈ schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor U →
      (∀ ⦃V : c.site⦄ (g : V ⟶ U), S g →
        ∃ S' ∈ schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor V,
          ∀ ⦃V' : c.site⦄ (f : V' ⟶ V), S' f → ∃ n : (Nc c).val.obj (op V'),
            IsDmConormalGraph c V' ((Mc c).val.map f.op ((Mc c).val.map g.op z)) n) →
      ∃ S' ∈ schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor U,
        ∀ ⦃V : c.site⦄ (f : V ⟶ U), S' f → ∃ n : (Nc c).val.obj (op V),
          IsDmConormalGraph c V ((Mc c).val.map f.op z) n := by
    intro U z S hS h
    refine exists_covering_of_covering
      (schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor) hS
      (fun V f => ∃ n : (Nc c).val.obj (op V),
        IsDmConormalGraph c V ((Mc c).val.map f.op z) n) (fun V g hg => ?_)
    obtain ⟨S', hS', h'⟩ := h g hg
    refine ⟨S', hS', fun V' f hf => ?_⟩
    rw [hcomp]
    exact h' f hf
  obtain ⟨R, hR, hcls⟩ := (dmConormalClass_quotient hX hF hi (c.inStack T)).1 y
  obtain ⟨S₀, hS₀, h₀⟩ := exists_dmSite_sieve c T hR
  refine local' T y S₀ hS₀ (fun T₁ g₁ hg₁ => ?_)
  obtain ⟨x, hx⟩ := hcls _ (h₀ g₁ hg₁)
  change dmConormalClass i hX hF (c.inStack T₁) x = (Mc c).val.map g₁.op y at hx
  obtain ⟨S₁, hS₁, h₁⟩ := exists_dmChartSquare_lift (i := i) (hF := hF) (hX := hX) c T₁
  refine local' T₁ _ S₁ hS₁ (fun T₂ g₂ hg₂ => ?_)
  obtain ⟨W, π, a, ha⟩ := h₁ g₂ hg₂
  let v₂ : c.inStack T₂ ⟶ c.inStack T₁ := (relativeChartSiteFunctor c.source.object).map g₂
  let x₂ : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op (c.inStack T₂)) :=
    (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.map v₂.op x
  have hx₂ : dmConormalClass i hX hF (c.inStack T₂) x₂ =
      (Mc c).val.map g₂.op ((Mc c).val.map g₁.op y) := by
    rw [← hx]
    exact (dmConormalClass_restrict hF hX i v₂ x).symm
  obtain ⟨R₂, hR₂, h₂⟩ := dmPoint_function_data i hX hF W.object
    (V := c.inStack T₂) (dmSectionPairPoint i hX hF a)
    (dmConormalKernelInclusion i hX hF (c.inStack T₂) x₂)
  obtain ⟨S₂, hS₂, h₂'⟩ := exists_dmSite_sieve c T₂ hR₂
  refine ⟨S₂, hS₂, fun T₃ g₃ hg₃ => ?_⟩
  obtain ⟨W', ρ, q, b', hq, hpb⟩ := h₂ _ (h₂' g₃ hg₃)
  obtain ⟨a', rfl⟩ := dmSectionPairPoint_surjective i hX hF W'.object (c.inStack T₃) q
  let v₃ : c.inStack T₃ ⟶ c.inStack T₂ := (relativeChartSiteFunctor c.source.object).map g₃
  let x₃ : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op (c.inStack T₃)) :=
    (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.map v₃.op x₂
  have hx₃ : dmConormalClass i hX hF (c.inStack T₃) x₃ =
      (Mc c).val.map g₃.op ((Mc c).val.map g₂.op ((Mc c).val.map g₁.op y)) := by
    rw [← hx₂]
    exact (dmConormalClass_restrict hF hX i v₃ x₂).symm
  have ha' : ((sectionPairFunctor i hX hF).map ρ).hom.app (op (c.inStack T₃)) a' =
      ((sectionPairFunctor i hX hF).obj W.object).obj.map v₃.op a :=
    dmSectionPairPoint_injective W.object (c.inStack T₃)
      ((dmSectionPairPoint_map i hX hF ρ a').symm.trans
        (hq.trans (dmSectionPairPoint_res i hX hF v₃ a)))
  have ha'' : ((sectionPairFunctor i hX hF).map (ρ ≫ π)).hom.app (op (c.inStack T₃)) a' =
      dmChartRestrictedSquare c T₃ := by
    rw [CategoryTheory.Functor.map_comp]
    change ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T₃))
      (((sectionPairFunctor i hX hF).map ρ).hom.app (op (c.inStack T₃)) a') = _
    rw [ha']
    refine (NatTrans.naturality_apply
      ((sectionPairFunctor i hX hF).map π).hom v₃.op a).trans ?_
    rw [ha]
    exact dmChartRestrictedSquare_restrict c g₃
  have hx' : dmConormalKernelInclusion i hX hF (c.inStack T₃) x₃ =
      dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a')
        (dmChartFunction W' b') := by
    refine (dmConormalKernelInclusion_naturality v₃ x₂).trans ?_
    rw [dmConormalPulledBackFunction_def]
    exact hpb.symm
  obtain ⟨m, hm⟩ := exists_isDmConormalLocalPair_of_pulledBack c T₃ W' (ρ ≫ π) a' ha'' b' x₃ hx'
  rw [hx₃] at hm
  exact ⟨(show (Nc c).val.obj (op T₃) from ULift.up m),
    isDmConormalGraph_of_pair c T₃ _ _ hm⟩

end HodgeAtoms
