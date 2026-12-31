module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_evaluation
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid
open scoped Classical

namespace HodgeAtoms

/-- A degree-`β` stable map over `Spec ℂ` whose numerical class is `d` has its evaluations
equal after composing with a proper map `f` for which `f_* d = 0`, without assuming an action
of a torus on source or target. -/
theorem contracted_evaluation_eq_ordinary
    (Y B : SmoothProjectiveComplexVariety)
    (f : Y.over ⟶ B.over) [IsProper f.left]
    (hbase : f.left ≫ B.structureMap = Y.structureMap)
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (hd : properNumericalCurvePushforward f.left hbase d.val = 0)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ∈ representedStableMapHomologyClasses Y.over d)
    (ξ : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj
        ⟨op (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))⟩)
    (i j : Fin n) :
    degreeEvaluationOver Y n β (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) i ξ ≫ f =
      degreeEvaluationOver Y n β (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) j ξ ≫ f := by
  let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
  letI : ModObj (T).X Y.over := CategoryTheory.ModObj.trivialAction (T).X Y.over
  letI : ModObj (T).X B.over := CategoryTheory.ModObj.trivialAction (T).X B.over
  letI : MulAction ℂˣ (ComplexPoint Y.over) :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  letI : MulAction ℂˣ (ComplexPoint B.over) :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := ⟨continuous_snd⟩
  letI : ContinuousSMul ℂˣ (ComplexPoint B.over) := ⟨continuous_snd⟩
  have hfT : IsModHom (T).X f := by
    refine ⟨?_⟩
    apply Over.OverMorphism.ext
    change pullback.snd (T).X.hom Y.over.hom ≫ Over.Hom.left f =
      Over.Hom.left (MonoidalCategoryStruct.whiskerLeft (T).X f) ≫
        pullback.snd (T).X.hom B.over.hom
    rw [← CategoryTheory.Over.whiskerLeft_left_snd (R := (T).X) (S := Y.over)
      (T := B.over) (f := f)]
  have hf : ∀ (t : ℂˣ) (y : ComplexPoint Y.over),
      Point.continuousMap f (t • y) = t • Point.continuousMap f y := by
    intro t y
    rfl
  exact contracted_evaluation_eq Y B f hbase hfT hf n d hd β hβ ξ i j

end HodgeAtoms
