module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_unique
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.Intertwines

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

variable {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
  {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}

local notation "RelativeChart" => RelativeDifferentialChart (f := f) (hX := hX) (hY := hY)

/-- On every chart, the restricted global universal pair agrees with the ordinary
scheme pair for the induced map, realized on the small étale site of the chart. -/
@[blueprint "stack_relative_differential_chart_comparison"]
theorem etaleDifferentialPair_chartComparison (c : RelativeChart) :
    ∃! e : (relativeChartRestriction c.source.object).obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism f hY hX).structureMap).1 ≅
          c.ordinaryModule,
      c.Intertwines
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism f hY hX).structureMap).2 e := by
  obtain ⟨e, he⟩ := etaleDifferentialPair_chartComparison_exists c
  refine ⟨e, he, ?_⟩
  intro e' he'
  exact (etaleDifferentialPair_chartComparison_unique c e e' he he').symm

end HodgeAtoms.Stack
