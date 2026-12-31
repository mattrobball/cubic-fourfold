module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class.api
import HodgeAtoms.Nodes.Concepts.bf_smooth_expected_full_cone
import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- On a smooth stack of the expected dimension the relative virtual class is fundamental. -/
@[blueprint "bf_virtual_class_smooth_expected_dimension"]
theorem behrendFantechiVirtualClass_smoothExpectedDimension
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (witness : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (smooth : SmoothAlgebraicStackOfDimension X (b + (r₀ : ℤ) - r₁)) :
    IsFundamentalRationalClass X hX (b + (r₀ : ℤ) - r₁)
      (behrendFantechiVirtualClass hX hB p E witness) := by
  let G := witness.presentation
  let V : StackOver (Spec (CommRingCat.of K)) := ⟨witness.V₁.total, witness.V₁.proj.vcomp X.toBase⟩
  let π : StackOver.Hom V X := Over.homMk witness.V₁.proj rfl
  let C : ClosedSubstack V.X :=
    cast (congrArg (fun Y : StackOver (Spec (CommRingCat.of K)) => ClosedSubstack Y.X)
      witness.bundleEq) (G.cone.subcone.inverseImage G.quotient.left)
  have hV : IsSeparatedDMFiniteType V :=
    Eq.mp (congrArg (fun Y => IsSeparatedDMFiniteType Y) witness.bundleEq) G.bundleDM
  have hπ : (witness.bundleEq ▸ G.projection).left = π.left :=
    congrArg (·.left) witness.projectionEq
  have flat : IsFlatMorphismDMStacks π.left := by
    rw [← hπ]
    exact Eq.rec (motive := fun Y (e : G.bundle = Y) =>
      IsFlatMorphismDMStacks (e ▸ G.projection).left) G.projectionFlat witness.bundleEq
  have pure : IsPureRelativeDimensionDMStacks π.left r₁ := by
    rw [← hπ]
    exact Eq.rec (motive := fun Y (e : G.bundle = Y) =>
      IsPureRelativeDimensionDMStacks (e ▸ G.projection).left r₁) G.projectionDim witness.bundleEq
  have full : IsIso (ClosedSubstack.inclusionOver V C).left :=
    Eq.rec (motive := fun Y (e : G.bundle = Y) =>
      IsIso (ClosedSubstack.inclusionOver Y
        (cast (congrArg (fun W : StackOver (Spec (CommRingCat.of K)) => ClosedSubstack W.X) e)
          (G.cone.subcone.inverseImage G.quotient.left))).left)
      (behrendFantechiConeWitness_full_of_smoothExpectedDimension hX hB p E smooth witness)
      witness.bundleEq
  obtain ⟨c, fundamental, pullback⟩ :=
    exists_fundamentalRationalClass_flatPullback hX hV smooth π flat pure C full
  rw [behrendFantechiVirtualClass_eq]
  change IsFundamentalRationalClass X hX _
    (coneChartZeroSectionClass X hX r₁ witness.M₁ witness.V₁ hV flat pure C _)
  unfold coneChartZeroSectionClass
  rw [← pullback]
  have inverse :
      rationalChowZeroSectionGysin X hX r₁ witness.M₁ witness.V₁ hV flat pure _
        (rationalChowFlatPullback hV hX π flat r₁ pure _ c) = c := by
    rw [HodgeAtoms.Stack.rationalChowZeroSectionGysin_def]
    exact LinearEquiv.symm_apply_apply _ _
  rw [inverse]
  exact fundamental

end HodgeAtoms.Stack
