module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.helpers_1
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionAffineChart
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.pullback_section_comp_naturality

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




































theorem projectiveCompletionGraphSection_natural
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    {v' v : bundle.total.toSchPseudofunctor.CoGrothendieck} (f : v' ⟶ v) :
    (⟨projectiveCompletionGraphSection X hX E hE bundle v',
      projectiveCompletionGraphSection_mem_affineChart X hX E hE bundle v'⟩ :
      (projectiveCompletionAffineChartSections X hX E hE).toFunctor.obj
        (op ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v'))) =
    (projectiveCompletionAffineChartSections X hX E hE).toFunctor.map
      ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f).op
      ⟨projectiveCompletionGraphSection X hX E hE bundle v,
        projectiveCompletionGraphSection_mem_affineChart X hX E hE bundle v⟩ := by
  let F_et := stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
    (stackFiniteLocallyFree_biprod_unit_rank E hE)
  let a := (Pseudofunctor.CoGrothendieck.map bundle.proj).map f
  apply Subtype.ext
  apply Subtype.ext
  apply (projectiveBundleTestMap_isPullback hX F_et hF_et a).hom_ext
  · refine (projectiveCompletionGraphSection_testMap X hX E hE bundle f).trans ?_
    exact ((projectiveBundleTestMap_isPullback hX F_et hF_et a).lift_fst _ _ _).symm
  · refine ((projectiveCompletionGraphSection X hX E hE bundle v').2).trans ?_
    exact ((projectiveBundleTestMap_isPullback hX F_et hF_et a).lift_snd _ _ _).symm















end ProjectiveCompletionData

end HodgeAtoms.Stack
