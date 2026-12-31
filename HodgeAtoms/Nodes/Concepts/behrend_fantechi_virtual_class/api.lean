module

public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
import all HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

theorem behrendFantechiVirtualClass_eq
    {X B : StackOver S} {b : ℤ}
    (hX : DM X) (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (witness : BehrendFantechiConeWitness hX hB p E r₁ r₀) :
    behrendFantechiVirtualClass hX hB p E witness =
      let G := witness.presentation
      let M₁ := witness.M₁
      let V₁ := witness.V₁
      let hBundle := witness.bundleEq
      let hProj := witness.projectionEq
      let hV : DM ⟨V₁.total, V₁.proj.vcomp X.toBase⟩ :=
        Eq.mp (congrArg (fun Y => DM Y) hBundle) G.bundleDM
      let hProjLeft : (hBundle ▸ G.projection).left = V₁.proj := congrArg (·.left) hProj
      let hFlat : IsFlatMorphismDMStacks
          (Over.homMk V₁.proj rfl : StackOver.Hom ⟨V₁.total, V₁.proj.vcomp X.toBase⟩ X).left :=
        Eq.mp (congrArg IsFlatMorphismDMStacks hProjLeft)
          (Eq.rec (motive := fun Y (e : G.bundle = Y) =>
            IsFlatMorphismDMStacks (e ▸ G.projection).left) G.projectionFlat hBundle)
      let hDim : IsPureRelativeDimensionDMStacks
          (Over.homMk V₁.proj rfl : StackOver.Hom ⟨V₁.total, V₁.proj.vcomp X.toBase⟩ X).left r₁ :=
        Eq.mp (congrArg (fun f => IsPureRelativeDimensionDMStacks f r₁) hProjLeft)
          (Eq.rec (motive := fun Y (e : G.bundle = Y) =>
            IsPureRelativeDimensionDMStacks (e ▸ G.projection).left r₁) G.projectionDim hBundle)
      let coneSubstack : ClosedSubstack V₁.total :=
        cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) hBundle)
          (G.cone.subcone.inverseImage G.quotient.left)
      coneChartZeroSectionClass X hX r₁ M₁ V₁ hV hFlat hDim coneSubstack
        (b + (r₀ : ℤ) - (r₁ : ℤ)) := by
  unfold behrendFantechiVirtualClass
  rfl

end HodgeAtoms.Stack
