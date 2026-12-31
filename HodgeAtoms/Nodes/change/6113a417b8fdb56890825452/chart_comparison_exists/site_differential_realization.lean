module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.restricted_differential_presheaf
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.ordinaryModule
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.site
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_scheme_map_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.presheaf_realization
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.ordinary_sheafifies

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open PresheafOfModulesOfCommRing PresheafOfModulesOfCommRing.DifferentialsConstruction

universe u

namespace HodgeAtoms.Stack

variable {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
  {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}

/-- The sheafified chart differential presheaf of the structure map of a relative chart is
the chart's ordinary module, compatibly with the derivations on global functions. -/
@[blueprint "stack_relative_differential_chart_site_differential_realization"]
theorem chartSiteDifferential_realization (c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY)) :
    ∃ e : (PresheafOfModules.sheafification
          (R := ⟨_, chartRealizationStructureRingPresheaf_isSheaf c.source.object.V⟩)
          (𝟙 (chartRealizationStructureRingPresheaf (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat))).obj
          (relativeChartDifferentialPresheaf c.source.object
            (inducedEtaleRingedToposMorphism f hY hX).structureMap) ≅
        c.ordinaryModule,
      ∀ (T : c.site) (a : globalFunctions T.object.V.obj),
        (e.hom.val.app (op T))
          (((PresheafOfModules.sheafificationAdjunction
              (R := ⟨_, chartRealizationStructureRingPresheaf_isSheaf c.source.object.V⟩)
              (𝟙 (chartRealizationStructureRingPresheaf (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙
                forget₂ CommRingCat RingCat))).unit.app
            (relativeChartDifferentialPresheaf c.source.object
              (inducedEtaleRingedToposMorphism f hY hX).structureMap)).app (op T)
            ((derivation' (inducedEtaleRingedToposMorphism f hY hX).structureMap.hom).d
              (X := op ((relativeChartSiteFunctor c.source.object).obj T))
              ((toSheafify (etaleTopology X.toSchPseudofunctor)
                (structurePresheaf X.toSchPseudofunctor)).app
                (op ((relativeChartSiteFunctor c.source.object).obj T)) a))) =
        ordinaryChartDerivationValue c.source.chart c.schemeMap T
          (schemeChartToBase_etale c.source.chart T) a := by
  obtain ⟨e₁, h₁⟩ := chartPresheaf_realization c
  obtain ⟨e₂, h₂⟩ := relativeChartOrdinary_sheafifies c
  refine ⟨e₁ ≪≫ e₂, ?_⟩
  intro T a
  have hstep : (e₂.hom.val.app (op T))
      ((e₁.hom.val.app (op T))
        (((PresheafOfModules.sheafificationAdjunction
            (R := ⟨_, chartRealizationStructureRingPresheaf_isSheaf c.source.object.V⟩)
            (𝟙 (chartRealizationStructureRingPresheaf (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙
              forget₂ CommRingCat RingCat))).unit.app
          (relativeChartDifferentialPresheaf c.source.object
            (inducedEtaleRingedToposMorphism f hY hX).structureMap)).app (op T)
          ((derivation' (inducedEtaleRingedToposMorphism f hY hX).structureMap.hom).d
            (X := op ((relativeChartSiteFunctor c.source.object).obj T))
            ((toSheafify (etaleTopology X.toSchPseudofunctor)
              (structurePresheaf X.toSchPseudofunctor)).app
              (op ((relativeChartSiteFunctor c.source.object).obj T)) a)))) =
      ordinaryChartDerivationValue c.source.chart c.schemeMap T
        (schemeChartToBase_etale c.source.chart T) a := by
    rw [h₁ T a]
    exact h₂ T _
  exact hstep

end HodgeAtoms.Stack
