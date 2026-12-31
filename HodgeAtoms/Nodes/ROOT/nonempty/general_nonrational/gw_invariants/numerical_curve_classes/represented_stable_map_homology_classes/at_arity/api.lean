module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes.at_arity
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes.at_arity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.RingTheory.Coalgebra.IsFrobenius

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory Opposite

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing

/-- Membership in the fixed-arity support is witnessed by an actual stable map over the point. -/
theorem mem_representedStableMapHomologyClassesAtArity
    (Y : Over (Spec (.of ℂ))) [IsProper Y.hom] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.hom)
    (β : Singular.IntegralSingularHomology 2 (ComplexPoint Y)) :
    β ∈ representedStableMapHomologyClassesAtArity Y n d ↔
      let point := Over.mk (𝟙 (Spec (.of ℂ)))
      letI : LocallyOfFiniteType point.hom :=
        inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
      ∃ f : Stack.GenusZeroStableMap Y n β point,
        QuotientAddGroup.mk (markedMapPointImageCycle Y.hom f.toStableMap.obj) = d.1 := by
  rfl

/-- A fixed-arity representative is in particular a representative at some arity. -/
theorem representedStableMapHomologyClassesAtArity_subset
    (Y : Over (Spec (.of ℂ))) [IsProper Y.hom] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.hom) :
    representedStableMapHomologyClassesAtArity Y n d ⊆
      representedStableMapHomologyClasses Y d := by
  intro β hβ
  obtain ⟨f, hf⟩ := (mem_representedStableMapHomologyClassesAtArity Y n d β).mp hβ
  exact ⟨n, f, hf⟩

/-- At fixed arity and numerical degree the stable-map homology support is finite. -/
theorem representedStableMapHomologyClassesAtArity_finite
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) :
    (representedStableMapHomologyClassesAtArity Y.over n d).Finite :=
  (representedStableMapHomologyClasses_finite Y d).subset
    (representedStableMapHomologyClassesAtArity_subset Y.over n d)

/-- The numerical image cycle depends only on the integral homology class of a stable map
over the point, even when the two marking counts differ. -/
theorem stableMap_point_numericalClass_eq_of_same_homology
    (Y : SmoothProjectiveComplexVariety) (n m : ℕ)
    (β : Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
    ∀ (f : Stack.GenusZeroStableMap Y.over n β (Over.mk (𝟙 (Spec (.of ℂ)))))
      (g : Stack.GenusZeroStableMap Y.over m β (Over.mk (𝟙 (Spec (.of ℂ))))),
      letI : TauCeti.AlgebraicGeometry.PrestableFamily
          (f.toStableMap.obj.of.obj.curve.toBase) :=
        f.toStableMap.obj.of.obj.curve.prestableFamily
      letI : IsNoetherian (f.toStableMap.obj.of.obj.curve.total) :=
        @TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType _ _
          f.toStableMap.obj.of.obj.curve.toBase _ _
          (inferInstanceAs (IsNoetherian (Spec (.of ℂ))))
      letI : TauCeti.AlgebraicGeometry.PrestableFamily
          (g.toStableMap.obj.of.obj.curve.toBase) :=
        g.toStableMap.obj.of.obj.curve.prestableFamily
      letI : IsNoetherian (g.toStableMap.obj.of.obj.curve.total) :=
        @TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType _ _
          g.toStableMap.obj.of.obj.curve.toBase _ _
          (inferInstanceAs (IsNoetherian (Spec (.of ℂ))))
      numericalCurveClassOfMap Y.structureMap
          (f.toStableMap.obj.of.obj.map ≫ Limits.pullback.fst Y.structureMap
            (𝟙 (Spec (.of ℂ)))) =
        numericalCurveClassOfMap Y.structureMap
          (g.toStableMap.obj.of.obj.map ≫ Limits.pullback.fst Y.structureMap
            (𝟙 (Spec (.of ℂ)))) := by
  intro f g
  have hclass := (gwInvariants Y).property.1.2.2.2.2.2
  exact (hclass n β f).symm.trans (hclass m β g)

/-- A represented homology class absent at the specified arity contributes zero. -/
theorem primaryCorrelator_eq_zero_of_not_representedAtArity
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (β : Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ∈ representedStableMapHomologyClasses Y.over d)
    (hn : β ∉ representedStableMapHomologyClassesAtArity Y.over n d) :
    primaryCorrelator Y n β = 0 := by
  let point := Over.mk (𝟙 (Spec (.of ℂ)))
  let : LocallyOfFiniteType point.hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  let : QuasiCompact point.hom :=
    inferInstanceAs (QuasiCompact (𝟙 (Spec (.of ℂ))))
  obtain ⟨m, g, hg⟩ := hβ
  have hEmpty : IsEmpty ((Stack.degreeStableMapProperty Y n β).prop ⟨op point⟩).FullSubcategory := by
    refine ⟨fun x => hn ((mem_representedStableMapHomologyClassesAtArity Y.over n d β).mpr ?_)⟩
    have hComparison :=
      (Stack.arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y n).2.1 point β
    have hDegree : finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n point x.obj β = ⊤ :=
      Eq.mp (congrFun hComparison x.obj) x.property.1
    have hLocus := congrArg (fun U : point.left.Opens => (U : Set point.left)) hDegree
    let family : (Stack.stableMapSlicePseudofunctor Y.structureMap n).obj ⟨op point⟩ :=
      ⟨x.obj, x.property.2⟩
    let f : Stack.GenusZeroStableMap Y.over n β point := ⟨family, hLocus⟩
    exact ⟨f, (stableMap_point_numericalClass_eq_of_same_homology Y n m β f g).trans hg⟩
  exact ((empty_and_degree_zero Y n β).1 (Or.inl hEmpty)).2.2

end HodgeAtoms
