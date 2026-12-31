module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_generators
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph_zero
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_differential_nat_on_classes

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- On a Cartesian refinement of a differential chart, an ideal representative and its
kernel section restrict to representatives of the same conormal class. -/
theorem restrict_chart_conormal_class {P Z : StackInGroupoids.{u}} {j : StackInGroupoids.Hom P Z}
    {hP : IsDeligneMumford P} {hZ : IsDeligneMumford Z}
    (c d : RelativeDifferentialChart (f := j) (hX := hP) (hY := hZ))
    [hc : AlgebraicGeometry.IsClosedImmersion c.schemeMap]
    [hd : AlgebraicGeometry.IsClosedImmersion d.schemeMap]
    (r : d.target.object ⟶ c.target.object) (v : d.source.object ⟶ c.source.object)
    (hpair : ((sectionPairFunctor j hZ hP).map r).hom.app (op d.source.object) d.square =
      ((sectionPairFunctor j hZ hP).obj c.target.object).obj.map v.op c.square)
    (sq : IsPullback d.schemeMap (dmEtaleChartMap v) (dmEtaleChartMap r) c.schemeMap)
    (σ : Γ(c.schemeMap.ker.sheaf, ⊤))
    (w : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism j hZ hP).structureMap).val.obj (op c.source.object))
    (hw : dmConormalKernelInclusion j hZ hP c.source.object w =
      dmConormalPulledBackFunction j hZ hP (dmSectionPairPoint j hZ hP c.square)
        (dmChartFunction c.target (c.schemeMap.ker.sheafι.app ⊤ σ))) :
    ∃ (τ : Γ(d.schemeMap.ker.sheaf, ⊤))
      (w' : (cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism j hZ hP).structureMap).val.obj (op d.source.object)),
      (conormalCartesianMap sq).app ⊤
        ((dmEtaleChartMap v).pullbackSections c.schemeMap.conormal.obj ⊤
          (Scheme.Modules.Hom.app c.schemeMap.conormalObjIsoPullbackKer.inv ⊤
            (c.schemeMap.pullbackSections c.schemeMap.ker.sheaf ⊤ σ))) =
        Scheme.Modules.Hom.app d.schemeMap.conormalObjIsoPullbackKer.inv ⊤
          (d.schemeMap.pullbackSections d.schemeMap.ker.sheaf ⊤ τ) ∧
      dmConormalKernelInclusion j hZ hP d.source.object w' =
        dmConormalPulledBackFunction j hZ hP (dmSectionPairPoint j hZ hP d.square)
          (dmChartFunction d.target (d.schemeMap.ker.sheafι.app ⊤ τ)) ∧
      (dmConormalModule j hZ hP).val.map v.op (dmConormalClass j hZ hP c.source.object w) =
        dmConormalClass j hZ hP d.source.object w' := by
  obtain ⟨τ, ht, hτ⟩ := conormalCartesianMap_app_top sq σ
  refine ⟨τ, _, hτ, ?_, dmConormalClass_restrict hP hZ j v w⟩
  rw [dmConormalKernelInclusion_restrict, hw, ht]
  exact dmConormalPulledBackFunction_chart_restrict (i := j) (hF := hP) (hX := hZ)
    (W := c.target) (W' := d.target) r v c.square d.square hpair _

end HodgeAtoms
