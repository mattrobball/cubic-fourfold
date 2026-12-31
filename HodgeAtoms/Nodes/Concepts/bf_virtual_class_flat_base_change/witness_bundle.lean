module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class.api

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
  (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
  (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
  (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)

/-- The presenting bundle of a marked cone witness is separated, Deligne–Mumford and of finite
type, and flat of pure relative dimension the rank; its marked cone has pure dimension
`b + r₀`. -/
theorem BehrendFantechiConeWitness.bundle_geometry :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨hE.V₁.total, hE.V₁.proj.vcomp X.toBase⟩
    let π : StackOver.Hom V X := Over.homMk hE.V₁.proj rfl
    let C : ClosedSubstack hE.V₁.total :=
      cast (congrArg (fun Y : StackOver (Spec (CommRingCat.of K)) => ClosedSubstack Y.X)
        hE.bundleEq)
        (hE.presentation.cone.subcone.inverseImage hE.presentation.quotient.left)
    IsSeparatedDMFiniteType V ∧ IsFlatMorphismDMStacks π.left ∧
      IsPureRelativeDimensionDMStacks π.left r₁ ∧
      ∀ x : GeometricPoint (C.toStackOver V).X,
        HasDimensionAt (C.toStackOver V) x (b + (r₀ : ℤ)) := by
  intro V π C
  have hπ : (hE.bundleEq ▸ hE.presentation.projection).left = π.left :=
    congrArg (·.left) hE.projectionEq
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Eq.mp (congrArg (fun Y => IsSeparatedDMFiniteType Y) hE.bundleEq)
      hE.presentation.bundleDM
  · rw [← hπ]
    exact Eq.rec (motive := fun Y (eqY : hE.presentation.bundle = Y) =>
      IsFlatMorphismDMStacks (eqY ▸ hE.presentation.projection).left)
      hE.presentation.projectionFlat hE.bundleEq
  · rw [← hπ]
    exact Eq.rec (motive := fun Y (eqY : hE.presentation.bundle = Y) =>
      IsPureRelativeDimensionDMStacks (eqY ▸ hE.presentation.projection).left r₁)
      hE.presentation.projectionDim hE.bundleEq
  · exact Eq.rec (motive := fun Y (eqY : hE.presentation.bundle = Y) =>
      ∀ x : GeometricPoint
        ((cast (congrArg (fun Z : StackOver (Spec (CommRingCat.of K)) => ClosedSubstack Z.X) eqY)
          (hE.presentation.cone.subcone.inverseImage
            hE.presentation.quotient.left)).toStackOver Y).X,
        HasDimensionAt
          ((cast (congrArg (fun Z : StackOver (Spec (CommRingCat.of K)) => ClosedSubstack Z.X) eqY)
            (hE.presentation.cone.subcone.inverseImage
              hE.presentation.quotient.left)).toStackOver Y)
          x (b + (r₀ : ℤ))) hE.coneDimension hE.bundleEq

/-- The Behrend–Fantechi class of a witness is the zero-section class of its marked cone in its
presenting bundle. -/
theorem behrendFantechiVirtualClass_eq_coneChart
    (hV : IsSeparatedDMFiniteType (⟨hE.V₁.total, hE.V₁.proj.vcomp X.toBase⟩ :
      StackOver (Spec (CommRingCat.of K))))
    (hf : IsFlatMorphismDMStacks (Over.homMk hE.V₁.proj rfl : StackOver.Hom
      (⟨hE.V₁.total, hE.V₁.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))) X).left)
    (hr : IsPureRelativeDimensionDMStacks (Over.homMk hE.V₁.proj rfl : StackOver.Hom
      (⟨hE.V₁.total, hE.V₁.proj.vcomp X.toBase⟩ :
        StackOver (Spec (CommRingCat.of K))) X).left r₁) :
    behrendFantechiVirtualClass hX hB p E hE =
      coneChartZeroSectionClass X hX r₁ hE.M₁ hE.V₁ hV hf hr
        (cast (congrArg (fun Y : StackOver (Spec (CommRingCat.of K)) => ClosedSubstack Y.X)
          hE.bundleEq)
          (hE.presentation.cone.subcone.inverseImage hE.presentation.quotient.left))
        (b + (r₀ : ℤ) - r₁) := by
  rw [behrendFantechiVirtualClass_eq]

end HodgeAtoms.Stack
