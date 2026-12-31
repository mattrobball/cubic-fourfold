module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphSection_natural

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





































theorem projectiveCompletionGraphMap_toBase
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E) :
    (totalStackPresheafLift bundle.proj (projectiveCompletionAffineChartSections X hX E hE).toFunctor
      (fun v => ⟨projectiveCompletionGraphSection X hX E hE bundle v,
        projectiveCompletionGraphSection_mem_affineChart X hX E hE bundle v⟩)
      (fun f => projectiveCompletionGraphSection_natural X hX E hE bundle f)).vcomp
        (projectiveCompletionAffineChart X hX E hE).toBase =
      bundle.proj.vcomp X.toBase := by
  rfl














end ProjectiveCompletionData

end HodgeAtoms.Stack
