module

public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectTwist
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DerivedPushforwardTwist
public import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence

import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.TwistedInverseImageStructureSheaf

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

theorem projectionTwistEquiv {X : Scheme.{u}} (L : X.Modules)
    [hL : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] :
    ∃ F : DerivedCategory X.Modules ≌ DerivedCategory X.Modules,
      ∃ _ : F.functor.CommShift ℤ, F.functor.IsTriangulated ∧ ∀ K, Nonempty (F.functor.obj K ≅ derivedTwist K L) := by
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L := hL
  let G := Stacks.SheafOfModules.Invertible.tensorModuleFunctor L
  let F := G.mapDerivedCategory
  have : G.asEquivalence.functor.Additive := inferInstanceAs G.Additive
  have hF : F.IsEquivalence :=
    inferInstanceAs (G.asEquivalence.functor.mapDerivedCategory.IsEquivalence)
  refine ⟨F.asEquivalence, (inferInstance : F.CommShift ℤ),
    (inferInstance : F.IsTriangulated), ?_⟩
  intro K
  have essQ : (DerivedCategory.Q (C := X.Modules)).EssSurj := inferInstance
  obtain ⟨P, ⟨e⟩⟩ := essQ.mem_essImage K
  exact ⟨F.mapIso e.symm ≪≫ G.mapDerivedCategoryFactors.app P ≪≫
    (derivedTwistQIso P L).symm ≪≫ derivedTwistMapIso e L⟩

end HodgeAtoms.SchemeGRR
