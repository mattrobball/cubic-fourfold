module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphMap
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section ProjectiveCompletionData

attribute [local instance] CategoryTheory.uliftCategory

variable {S : Scheme.{u}} (X : StackOver S) (hX : IsDeligneMumford X.X)
  {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
  (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)









































/-- The canonical section `σ = j ∘ 0_V : X ⟶ P` of `q : P_X(E ⊕ 𝒪_X) ⟶ X`. -/
def projectiveCompletionSectionSigma
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E) :
    StackOver.Hom X (projectiveCompletionProjPair X hX E hE).1 :=
  CategoryStruct.comp
    (X := StackOver.toOver X)
    (Y := StackOver.toOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩)
    (Z := StackOver.toOver (projectiveCompletionProjPair X hX E hE).1)
    (vectorBundleZeroSectionOver X hX E bundle)
    (CategoryStruct.comp
      (X := StackOver.toOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩)
      (Y := StackOver.toOver (projectiveCompletionAffineChart X hX E hE))
      (Z := StackOver.toOver (projectiveCompletionProjPair X hX E hE).1)
      (projectiveCompletionGraphMap X hX E hE bundle)
      (projectiveCompletionAffineChartIncl X hX E hE))










end ProjectiveCompletionData

end HodgeAtoms.Stack
