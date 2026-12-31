module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.ordinaryModule
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.site

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open PresheafOfModulesOfCommRing

universe u

namespace HodgeAtoms.Stack

variable {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
  {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}

/-- The ordinary module of a relative chart is already a sheaf on the chart site:
its sheafification is itself, via the counit of the sheafification adjunction, and
the counit carries the sheafification unit of a section back to that section. -/
@[blueprint "stack_relative_differential_chart_ordinary_sheafifies"]
theorem relativeChartOrdinary_sheafifies
    (c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY)) :
    ∃ e : (PresheafOfModules.sheafification
          (R := ⟨_, chartRealizationStructureRingPresheaf_isSheaf c.source.object.V⟩)
          (𝟙 (chartRealizationStructureRingPresheaf (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat))).obj c.ordinaryModule.val ≅ c.ordinaryModule,
      ∀ (T : c.site) (x : c.ordinaryModule.val.obj (op T)),
        (e.hom.val.app (op T))
          (((PresheafOfModules.sheafificationAdjunction
              (R := ⟨_, chartRealizationStructureRingPresheaf_isSheaf c.source.object.V⟩)
              (𝟙 (chartRealizationStructureRingPresheaf (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙
                forget₂ CommRingCat RingCat))).unit.app c.ordinaryModule.val).app (op T) x) = x := by
  set adj := PresheafOfModules.sheafificationAdjunction
    (R := ⟨_, chartRealizationStructureRingPresheaf_isSheaf c.source.object.V⟩)
    (𝟙 (chartRealizationStructureRingPresheaf (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙
      forget₂ CommRingCat RingCat)) with hadj
  refine ⟨(asIso adj.counit).app c.ordinaryModule, ?_⟩
  intro T x
  exact congrArg (fun φ => φ.app (op T) x) (adj.right_triangle_components c.ordinaryModule)

end HodgeAtoms.Stack
