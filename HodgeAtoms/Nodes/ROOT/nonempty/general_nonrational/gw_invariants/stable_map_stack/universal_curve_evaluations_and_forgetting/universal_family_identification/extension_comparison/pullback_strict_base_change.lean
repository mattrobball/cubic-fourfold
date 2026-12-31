module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import TauCeti.CategoryTheory.Comma.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.summand_base_change

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open Limits Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Base-change coherence of the strict model of the tautological projection in
`universalFamilyExtensionPullbackEquivalence`, sealed behind one predicate so
statements need not elaborate `SummandStrictBaseChange` at stable-map fibres.
The classifying-family half of the coherence is not yet sealed here: stating it
with the functor equality on summands as a binder makes the kernel time out at
stable-map fibres (assessment 669 route, continued by the next seat). -/
def pullbackEquivalence_projectionBaseChange
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    ∀ (strictU : (sliceExtension U.1).StrongTrans (sliceExtension M))
      (strictUeq : ∀ (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ)),
        ((inclFibre (F := U.1) R g) ⋙ (strictU.app ⟨op R⟩).toFunctor) =
          (((U.2.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := M) R g))),
    Prop := by
  intro B M U strictU strictUeq
  exact SummandStrictBaseChange (F := U.1) (G := M) U.2 strictU strictUeq

/-- The sealed projection base-change predicate, unfolded. -/
theorem pullbackEquivalence_projectionBaseChange_iff
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    ∀ (strictU : (sliceExtension U.1).StrongTrans (sliceExtension M))
      (strictUeq : ∀ (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ)),
        ((inclFibre (F := U.1) R g) ⋙ (strictU.app ⟨op R⟩).toFunctor) =
          (((U.2.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := M) R g))),
      pullbackEquivalence_projectionBaseChange Y n β strictU strictUeq ↔
        SummandStrictBaseChange U.2 strictU strictUeq := by
  intro B M U strictU strictUeq
  exact Iff.rfl

end HodgeAtoms.Stack
