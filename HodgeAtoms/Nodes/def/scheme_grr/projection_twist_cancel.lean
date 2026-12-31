module

public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectTwist
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DerivedPushforwardTwist
public import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceSectionMultiplication
import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwistTensorPow
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.Associativity

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Stacks Stacks.Chow
open Stacks.AlgebraicGeometry (projectiveSpaceOver)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open Stacks.Cohomology.PerfectComplexes (IsPerfect)
open scoped TensorProduct
open Stacks.AlgebraicGeometry (derivedPushforwardModules)
universe u
attribute [local instance 10000] HasDerivedCategory.standard

namespace HodgeAtoms.SchemeGRR

/-- **Successive twists add degrees**: twisting a derived object on `ℙⁿ_T` by `𝒪(a)` and then
by `𝒪(b)` is isomorphic to twisting by `𝒪(a + b)`. By associativity of the derived tensor
product this is `K ⊗^L (𝒪(a)[0] ⊗^L 𝒪(b)[0])`; the inner tensor product is computed termwise
as `𝒪(a) ⊗ 𝒪(b)` (both twists are invertible, hence flat), and `twistOverMulIso` identifies
that with `𝒪(a + b)`. -/
theorem projectionTwistCancel (T : Scheme.{u}) (n : ℕ)
    (K : DerivedCategory (projectiveSpaceOver n T).Modules) (a b : ℤ) :
    Nonempty (derivedTwist (derivedTwist K (twistOver n T a)) (twistOver n T b) ≅
      derivedTwist K (twistOver n T (a+b))) := by
  -- The inner derived tensor product `𝒪(a)[0] ⊗^L 𝒪(b)[0]`, computed termwise, is
  -- `𝒪(a + b)[0]`: first `derivedTwistQIso` at the complex `𝒪(a)[0]`, then the comparison
  -- of a functor applied to a single complex with the single complex of the value, then
  -- `twistOverMulIso` at the module level.
  have step2 : derivedTwist (DerivedCategory.Q.obj (singleZero (twistOver n T a)))
        (twistOver n T b) ≅
      DerivedCategory.Q.obj (singleZero (twistOver n T (a + b))) :=
    derivedTwistQIso (singleZero (twistOver n T a)) (twistOver n T b) ≪≫
      DerivedCategory.Q.mapIso
        ((HomologicalComplex.singleMapHomologicalComplex (twistFunctor (twistOver n T b))
          (ComplexShape.up ℤ) 0).app (twistOver n T a)) ≪≫
      DerivedCategory.Q.mapIso
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).mapIso
          (Stacks.AlgebraicGeometry.ProjTwistTensorPow.twistOverMulIso n T a b))
  -- Assemble: associativity of `⊗^L` moves the second twist next to the first, then the
  -- inner computation above applies in the second factor.
  refine ⟨Stacks.SheafOfModules.DerivedMonoidal.derivedTensorAssociator
      (projectiveSpaceOver n T).sheaf
      (Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
        (projectiveSpaceOver n T).sheaf) K
      (DerivedCategory.Q.obj (singleZero (twistOver n T a)))
      (DerivedCategory.Q.obj (singleZero (twistOver n T b))) ≪≫
    ((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor
      (projectiveSpaceOver n T).sheaf).obj K).mapIso step2⟩

end HodgeAtoms.SchemeGRR
