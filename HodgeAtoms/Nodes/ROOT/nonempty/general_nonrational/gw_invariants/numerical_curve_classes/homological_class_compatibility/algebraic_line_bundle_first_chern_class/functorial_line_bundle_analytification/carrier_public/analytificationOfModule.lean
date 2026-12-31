module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pointwise_evaluation_sheaf_morphism
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Analytification of an algebraic line bundle

The analytified module is the pullback of the algebraic module along the specific sheaf morphism
whose sections are pointwise evaluation in the complex-point charts.

Specialisation note: the base `ℂ` and the model space `Fin d → ℂ` are not arbitrary choices
that a more general library notion would replace. They are the arguments fixed by the two
providers this construction composes: `ComplexPoint Y` is the space of `ℂ`-points of a scheme
over `Spec ℂ`, and `TauCeti.holomorphicStructureSheaf` is the sheaf of holomorphic functions
for a model with corners over `ℂ`, here the model space `Fin d → ℂ` supplied by smoothness of
relative dimension `d`. Analytification into holomorphic functions only has this form over `ℂ`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

/-- Analytify an algebraic module on a smooth complex scheme by extension of scalars along
pointwise evaluation into the existing holomorphic structure sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.carrier"]
noncomputable def analytificationOfModule
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (L : Y.left.Modules) :=
  let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
    TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
  letI : (Opens.map a).IsContinuous
      (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint Y))) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map a
    · exact coverPreserving_opens_map a
  let φ_Y := pointwiseEvaluationRingSheafMorphism Y d a rfl
  letI : (PresheafOfModules.pushforward φ_Y.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  letI : (SheafOfModules.pushforward φ_Y).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward φ_Y
  (SheafOfModules.pullback (F := Opens.map a) φ_Y).obj L


end HodgeAtoms
