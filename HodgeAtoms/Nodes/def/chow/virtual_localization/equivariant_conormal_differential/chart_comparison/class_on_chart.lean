module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.dmChartMap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_canonical_chart_arrow
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph_zero
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair_restrict
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_differential_nat_on_classes

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

theorem ker_pull_section {Y W : Scheme.{u}} (ρ : W ⟶ Y) (I : Y.IdealSheafData)
    (σ : Γ(I.sheaf, ⊤)) :
    ((Scheme.Modules.pullback ρ).map I.sheafι ≫
      (Scheme.Modules.pullbackObjUnitIso ρ).hom).app ⊤ (ρ.pullbackSections I.sheaf ⊤ σ) =
        ρ.appTop (I.sheafι.app ⊤ σ) := by
  refine (congrArg (fun t => (Scheme.Modules.pullbackObjUnitIso ρ).hom.app ⊤ t)
    (Scheme.Hom.pullbackSections_naturality ρ _ ⊤ I.sheafι σ)).trans ?_
  have h := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε ρ ⊤ (I.sheafι.app ⊤ σ)
  simp only [Scheme.Modules.sectionsFunctor_ε] at h
  exact h

theorem conormal_pull_section {Y W U T : Scheme.{u}} (j : U ⟶ Y) [IsClosedImmersion j]
    (t : T ⟶ W) (ρ : W ⟶ Y) (q : T ⟶ U) (w : t ≫ ρ = q ≫ j)
    (σ : Γ(j.ker.sheaf, ⊤)) :
    ((Scheme.Modules.pullback q).map j.conormalObjIsoPullbackKer.inv).app ⊤
      ((schemeModulePullbackSquare _ _ _ _ w j.ker.sheaf).app ⊤
        (t.pullbackSections _ ⊤ (ρ.pullbackSections j.ker.sheaf ⊤ σ))) =
    q.pullbackSections j.conormal.obj ⊤
      (Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤ (j.pullbackSections j.ker.sheaf ⊤ σ)) := by
  rw [schemeModulePullbackSquare_def]
  exact (congrArg (fun z => ((Scheme.Modules.pullback q).map
    j.conormalObjIsoPullbackKer.inv).app ⊤ z)
      (Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSections
        (show CommSq t q ρ j from ⟨w⟩) _ σ)).trans
    (Scheme.Hom.pullbackSections_naturality q _ ⊤ j.conormalObjIsoPullbackKer.inv _)

variable {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
  {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}

theorem IsDmConormalChartComparison.app_dmConormalClass
    (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
    [IsClosedImmersion c.schemeMap]
    {e : (relativeChartRestriction c.source.object).obj (dmConormalModule i hX hF) ≅
      etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
        c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap)}
    (he : IsDmConormalChartComparison c e) (T : c.site)
    (σ : Γ(c.schemeMap.ker.sheaf, ⊤))
    (w : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op c.source.object))
    (hw : dmConormalKernelInclusion i hX hF c.source.object w =
      dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF c.square)
        (dmChartFunction c.target (c.schemeMap.ker.sheafι.app ⊤ σ))) :
    e.hom.val.app (op T)
      ((dmConormalModule i hX hF).val.map (sliceChartArrow hF c.source.object T.object).op
        (dmConormalClass i hX hF c.source.object w)) =
      ULift.up ((dmChartMap c T).pullbackSections c.schemeMap.conormal.obj ⊤
        (Scheme.Modules.Hom.app c.schemeMap.conormalObjIsoPullbackKer.inv ⊤
          (c.schemeMap.pullbackSections c.schemeMap.ker.sheaf ⊤ σ))) := by
  let π := 𝟙 c.target.object
  let v := sliceChartArrow hF c.source.object T.object
  let a := dmChartRestrictedSquare c T
  have ha : ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T)) a =
      dmChartRestrictedSquare c T := by
    rw [show π = 𝟙 _ from rfl, CategoryTheory.Functor.map_id]
    rfl
  have ha' := ha.trans (dmChartRestrictedSquare_def c T)
  let ρ := dmEtaleChartMap (W := c.target) (W' := c.target) π
  let s := ρ.pullbackSections c.schemeMap.ker.sheaf ⊤ σ
  let x := (cotangentKernelInSourceRing.{u + 1}
    (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.map v.op w
  have hx : dmConormalKernelInclusion i hX hF (c.inStack T) x =
      dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a)
        (dmChartFunction c.target (((Scheme.Modules.pullback ρ).map c.schemeMap.ker.sheafι ≫
          (Scheme.Modules.pullbackObjUnitIso ρ).hom).app ⊤ s)) := by
    refine (dmConormalKernelInclusion_restrict hF hX i v w).trans ?_
    dsimp only [s]
    rw [hw, ker_pull_section]
    exact dmConormalPulledBackFunction_chart_restrict (W := c.target) (W' := c.target)
      π v c.square a ha' _
  have hsq := dmChartPairMap_comp_eq c T c.target π a ha
  have happ := (isDmConormalChartComparison_iff c e).mp he T c.target π a ha hsq s x hx
  have hr := dmConormalClass_restrict hF hX i v w
  refine (congrArg (fun t => e.hom.val.app (op T) t) hr).trans (happ.trans ?_)
  exact congrArg ULift.up (conormal_pull_section c.schemeMap _ ρ _ hsq σ)

end HodgeAtoms
