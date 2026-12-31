module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.dmChartMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_canonical_chart_arrow
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

/-- A function on the scheme of a chart is the sheafified pullback of the corresponding global
function along the chart isomorphism. -/
theorem dmChartFunction_def {Z : StackInGroupoids.{u}}
    (W : SchemeChartEtaleObjectData Z.toSchPseudofunctor) (b : Γ(W.U, ⊤)) :
    dmChartFunction W b =
      (toSheafify (etaleTopology Z.toSchPseudofunctor)
        (structurePresheaf Z.toSchPseudofunctor)).app (op W.object)
        (globalFunctionsMap W.chart.hom.hom ((representedGlobalSectionsEvaluation W.U).symm b)) := by
  rfl

/-- The comparison of composite pullbacks around a commutative square of schemes, unfolded. -/
theorem schemeModulePullbackSquare_def {A B C E : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ E) (c : A ⟶ C)
    (d : C ⟶ E) (w : a ≫ b = c ≫ d) (M : E.Modules) :
    schemeModulePullbackSquare a b c d w M =
      (Scheme.Modules.pullbackCompIsoOfCommSq ⟨w⟩).hom.app M := by
  rfl

section Charts

variable {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
  {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}

local notation "Chart" => RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)

/-- The map of chart schemes of a section pair from an étale scheme over the source chart. -/
theorem dmChartPairMap_def {Y : StackInGroupoids.{u}} {j : StackInGroupoids.Hom F Y}
    {hY : IsDeligneMumford Y} (c : Chart) (T : c.site)
    (W : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (a : ((sectionPairFunctor j hY hF).obj W.object).obj.obj (op (c.inStack T))) :
    dmChartPairMap c T W a = relativeChartMap j hF hY ⟨c.inStack T, T.U, T.chart⟩ W a := by
  rfl

/-- The restriction of the chart square to an étale scheme over the source chart. -/
theorem dmChartRestrictedSquare_def (c : Chart) (T : c.site) :
    dmChartRestrictedSquare c T =
      ((sectionPairFunctor i hX hF).obj c.target.object).obj.map
        (sliceChartArrow hF c.source.object T.object).op c.square := by
  rfl

/-- The canonical comparison of the conormal module on a Cartesian chart, unfolded. -/
theorem isDmConormalChartComparison_iff (c : Chart) [IsClosedImmersion c.schemeMap]
    (e : (relativeChartRestriction c.source.object).obj (dmConormalModule i hX hF) ≅
      etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
        c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap)) :
    IsDmConormalChartComparison c e ↔
      ∀ (T : c.site) (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
        (π : W.object ⟶ c.target.object)
        (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op (c.inStack T)))
        (_ : ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T)) a =
          dmChartRestrictedSquare c T)
        (w : dmChartPairMap c T W a ≫ dmEtaleChartMap π = dmChartMap c T ≫ c.schemeMap)
        (s : Γ((Scheme.Modules.pullback (dmEtaleChartMap π)).obj c.schemeMap.ker.sheaf, ⊤))
        (x : (cotangentKernelInSourceRing.{u + 1}
          (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op (c.inStack T))),
        dmConormalKernelInclusion i hX hF _ x =
            dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a)
              (dmChartFunction W
                (((Scheme.Modules.pullback (dmEtaleChartMap π)).map c.schemeMap.ker.sheafι ≫
                  (Scheme.Modules.pullbackObjUnitIso (dmEtaleChartMap π)).hom).app ⊤ s)) →
          e.hom.val.app (op T) (dmConormalClass i hX hF _ x) =
            ULift.up (((Scheme.Modules.pullback (dmChartMap c T)).map
              c.schemeMap.conormalObjIsoPullbackKer.inv).app ⊤
              ((schemeModulePullbackSquare _ _ _ _ w c.schemeMap.ker.sheaf).app ⊤
                (Scheme.Hom.pullbackSections (dmChartPairMap c T W a) _ ⊤ s))) := by
  rfl

end Charts

end HodgeAtoms
