module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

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







































theorem vectorBundleZeroSectionOver_toBase
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E) :
    bundle.zero.vcomp (bundle.proj.vcomp X.toBase) = X.toBase := by
  calc
    bundle.zero.vcomp (bundle.proj.vcomp X.toBase) =
        (bundle.zero.vcomp bundle.proj).vcomp X.toBase := by
      exact (stackInGroupoidsCategory.assoc bundle.zero bundle.proj X.toBase).symm
    _ = X.toBase := by
      rw [bundle.proj_zero]
      exact stackInGroupoidsCategory.id_comp X.toBase












end ProjectiveCompletionData

end HodgeAtoms.Stack
