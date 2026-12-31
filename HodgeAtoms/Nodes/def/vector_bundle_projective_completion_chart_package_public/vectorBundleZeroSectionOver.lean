module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver_toBase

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








































/-- The zero section `0_V : X ⟶ V` as a morphism over the base scheme `S`. -/
def vectorBundleZeroSectionOver
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E) :
    StackOver.Hom X ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ :=
  CategoryTheory.Over.homMk bundle.zero (vectorBundleZeroSectionOver_toBase X hX E bundle)











end ProjectiveCompletionData

end HodgeAtoms.Stack
