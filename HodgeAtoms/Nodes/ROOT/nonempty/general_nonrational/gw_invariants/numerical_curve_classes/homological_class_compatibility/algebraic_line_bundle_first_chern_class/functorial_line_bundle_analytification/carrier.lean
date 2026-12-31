module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.carrier_public.analytificationOfModule

/-!
# Analytification of an algebraic line bundle

The analytified module is the pullback of the algebraic module along the specific sheaf morphism
whose sections are pointwise evaluation in the complex-point charts.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms


/-- Analytification is pullback along the pointwise evaluation morphism of ring sheaves. -/
theorem analytificationOfModule_eq_pullback_pointwiseEvaluation
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (F : Y.left.Modules) (a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat)
    (ha : TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩ = a) :
    letI : (Opens.map a).IsContinuous
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (TopCat.of (ComplexPoint Y))) := by
      apply Functor.isContinuous_of_coverPreserving
      · exact compatiblePreserving_opens_map a
      · exact coverPreserving_opens_map a
    let φ := pointwiseEvaluationRingSheafMorphism Y d a ha
    letI := PresheafOfModules.instIsRightAdjointPushforward φ.hom
    letI := SheafOfModules.instIsRightAdjointPushforward φ
    analytificationOfModule Y d F = (SheafOfModules.pullback (F := Opens.map a) φ).obj F := by
  subst a
  rfl

end HodgeAtoms
