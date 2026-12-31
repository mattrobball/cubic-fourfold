module

public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.globalTwoTermPresentation
import all HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.globalTwoTermPresentation

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

attribute [local instance] smallEtaleHasDerivedCategory

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)

/-- The degree -1 term of the resolution presentation is the degree -1 term of the
resolution complex. -/
theorem globalTwoTermPresentationOfResolution_neg_eq {X B : StackOver S} {b : ℤ}
    (hX : DM X) (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) :
    (globalTwoTermPresentationOfResolution hX hB p E).neg = E.resolution.X (-1) := by
  rfl

/-- The degree 0 term of the resolution presentation is the degree 0 term of the
resolution complex. -/
theorem globalTwoTermPresentationOfResolution_zero_eq {X B : StackOver S} {b : ℤ}
    (hX : DM X) (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) :
    (globalTwoTermPresentationOfResolution hX hB p E).zero = E.resolution.X 0 := by
  rfl

end HodgeAtoms.Stack
