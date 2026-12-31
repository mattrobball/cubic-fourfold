module

public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility
public import TauCeti.AlgebraicGeometry.Sites.Big.Module

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The induced map between chart schemes commutes with their maps to the represented base. -/
theorem dmEtaleChartMap_comp_schemeChartToBase {S : StackInGroupoids.{u}} {Z : Scheme.{u}}
    {A B : InducedCategory (AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData S.toSchPseudofunctor => A.object)}
    (f : B ⟶ A) (g : S.toSchPseudofunctor.StrongTrans (schemeStack Z).toSchPseudofunctor) :
    dmEtaleChartMap (Z := S) (W' := B) (W := A) f.hom ≫ schemeChartToBase A g =
      schemeChartToBase B g := by
  rw [dmEtaleChartMap_def]
  exact chartRealizationRestrictionBaseCompatibility S.toSchPseudofunctor Z
    (Opposite.op A) (Opposite.op B) (Opposite.op f) g

/-- The over-arrow from the named chart map agrees with the one expressed through the
chart isomorphisms. -/
theorem dmEtaleChartMap_over_homMk_eq {S : StackInGroupoids.{u}} {Z : Scheme.{u}}
    {A B : InducedCategory (AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData S.toSchPseudofunctor => A.object)}
    (f : B ⟶ A) (g : S.toSchPseudofunctor.StrongTrans (schemeStack Z).toSchPseudofunctor) :
    (Over.homMk (dmEtaleChartMap (Z := S) (W' := B) (W := A) f.hom)
        (dmEtaleChartMap_comp_schemeChartToBase f g) :
        Over.mk (schemeChartToBase B g) ⟶ Over.mk (schemeChartToBase A g)) =
      Over.homMk
        (AlgSpace.ofScheme.preimage
          (B.chart.inv ≫ f.hom.φ ≫ A.chart.hom))
        (chartRealizationRestrictionBaseCompatibility S.toSchPseudofunctor Z
          (Opposite.op A) (Opposite.op B) (Opposite.op f) g) := by
  apply Over.OverMorphism.ext
  simp only [Over.homMk_left, dmEtaleChartMap_def]

/-- Restricting a big-site section along two equal arrows between over-schemes is the same. -/
theorem bigSectionsRestrict_congr_arrow_eq {Z : Scheme.{u}} {N : Z.Modules} {T T' : Over Z}
    {f₁ f₂ : T ⟶ T'} (h : f₁ = f₂)
    (s : (N.bigPresheaf.presheaf ⋙ forget AddCommGrpCat).obj (Opposite.op T')) :
    Scheme.Modules.bigSectionsRestrict N f₁ s =
      Scheme.Modules.bigSectionsRestrict N f₂ s := by
  rw [h]

/-- Restricting a big-site section along the over-arrow from the named chart map agrees with
restricting along the over-arrow expressed through the chart isomorphisms. -/
theorem dmEtaleChartMap_bigSectionsRestrict_eq {S : StackInGroupoids.{u}} {Z : Scheme.{u}}
    {A B : InducedCategory (AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData S.toSchPseudofunctor => A.object)}
    (f : B ⟶ A) (g : S.toSchPseudofunctor.StrongTrans (schemeStack Z).toSchPseudofunctor)
    {N : Z.Modules}
    (s : (N.bigPresheaf.presheaf ⋙ forget AddCommGrpCat).obj
      (Opposite.op (Over.mk (schemeChartToBase A g)))) :
    Scheme.Modules.bigSectionsRestrict N
        (Over.homMk (dmEtaleChartMap (Z := S) (W' := B) (W := A) f.hom)
          (dmEtaleChartMap_comp_schemeChartToBase f g) :
          Over.mk (schemeChartToBase B g) ⟶ Over.mk (schemeChartToBase A g)) s =
      Scheme.Modules.bigSectionsRestrict N
        (Over.homMk
          (AlgSpace.ofScheme.preimage
            (B.chart.inv ≫ f.hom.φ ≫ A.chart.hom))
          (chartRealizationRestrictionBaseCompatibility S.toSchPseudofunctor Z
            (Opposite.op A) (Opposite.op B) (Opposite.op f) g) :
          Over.mk (schemeChartToBase B g) ⟶ Over.mk (schemeChartToBase A g)) s :=
  bigSectionsRestrict_congr_arrow_eq (dmEtaleChartMap_over_homMk_eq f g) s

end HodgeAtoms.Stack
