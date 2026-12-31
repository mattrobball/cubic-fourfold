module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.restriction_sheafifies
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.site_differential_realization
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_space
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.Intertwines

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

variable {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
  {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}

local notation "RelativeChart" => RelativeDifferentialChart (f := f) (hX := hX) (hY := hY)

/-- Existence of the compatible chart comparison isomorphism. -/
@[blueprint "stack_relative_differential_chart_comparison_exists"]
theorem etaleDifferentialPair_chartComparison_exists (c : RelativeChart) :
    ∃ e : (relativeChartRestriction c.source.object).obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism f hY hX).structureMap).1 ≅
          c.ordinaryModule,
      c.Intertwines
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism f hY hX).structureMap).2 e := by
  obtain ⟨Bsite, hContains⟩ :=
    Stacks.AlgebraicGeometry.BigFppfSite.exists_containing ({c.target.U, c.source.U} : Set Scheme.{u})
  have hSW : Bsite.Contains c.target.U := hContains _ (by simp)
  have hSV : Bsite.Contains c.source.U := hContains _ (by simp)
  obtain ⟨w1, hw1, hw, w2, hv1, hv, GY, eRestrict, eOrd, hsq, chartIso,
    hchartIso, hderivlib, hderivlib_eq, e, he, hderiv⟩ :=
    etaleDifferentialPair_chartComparison_space c Bsite hSW hSV
  exact ⟨e, hderiv⟩

end HodgeAtoms.Stack
