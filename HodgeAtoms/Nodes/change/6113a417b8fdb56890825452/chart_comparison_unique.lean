module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_hom_ext
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.Intertwines

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

variable {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
  {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}

local notation "RelativeChart" => RelativeDifferentialChart (f := f) (hX := hX) (hY := hY)

/-- Uniqueness of the compatible chart comparison isomorphism. -/
@[blueprint "stack_relative_differential_chart_comparison_unique"]
theorem etaleDifferentialPair_chartComparison_unique (c : RelativeChart)
    (e e' : (relativeChartRestriction c.source.object).obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism f hY hX).structureMap).1 ≅
        c.ordinaryModule)
    (he : c.Intertwines
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism f hY hX).structureMap).2 e)
    (he' : c.Intertwines
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism f hY hX).structureMap).2 e') :
    e = e' := by
  apply Iso.ext
  have hgen : ∀ (T : c.site) (a : globalFunctions T.object.V.obj),
      (e.hom.val.app (op T))
          ((sheafDifferentialPair (inducedEtaleRingedToposMorphism f hY hX).structureMap).2.d
            (X := op ((relativeChartSiteFunctor c.source.object).obj T))
            ((toSheafify _ (structurePresheaf X.toSchPseudofunctor)).app
              (op ((relativeChartSiteFunctor c.source.object).obj T)) a)) =
        (e'.hom.val.app (op T))
          ((sheafDifferentialPair (inducedEtaleRingedToposMorphism f hY hX).structureMap).2.d
            (X := op ((relativeChartSiteFunctor c.source.object).obj T))
            ((toSheafify _ (structurePresheaf X.toSchPseudofunctor)).app
              (op ((relativeChartSiteFunctor c.source.object).obj T)) a)) := by
    intro T a
    rw [he T a, he' T a]
  exact relativeChartRestriction_homExt c e.hom e'.hom hgen

end HodgeAtoms.Stack
