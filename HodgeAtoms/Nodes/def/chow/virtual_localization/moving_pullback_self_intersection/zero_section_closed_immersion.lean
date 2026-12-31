module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver.api
import Mathlib.CategoryTheory.MorphismProperty.Representable

/-!
# The zero section of a vector bundle is a closed immersion, over any base

The zero section of a rank-`r` total space with zero section over a stack is a closed
immersion of stacks, over an arbitrary base scheme (the existing predecessor
`bundleZeroSection_closedImmersion` is stated only over `Spec ℂ`).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The zero section of a rank-`r` total space with zero section over a stack is a closed
immersion of stacks, over an arbitrary base scheme. -/
theorem vectorBundleZeroSection_isClosedImmersion {B : Scheme.{u}} (X : StackOver B)
    (hX : IsDeligneMumford X.X) (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E) :
    HodgeAtoms.Stack.IsClosedImmersion bundle.zero := by
  refine ⟨X.X.isGroupoid, bundle.total.isGroupoid, fun T t => ?_⟩
  obtain ⟨Z, j, hjCI, R, hSpace, hBase⟩ :=
    bundle_zero_spaceRep bundle.toBundleTotalGeography T t
  refine ⟨R, ?_⟩
  have hYon : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (yoneda.map j) :=
    MorphismProperty.relative_map (P := @AlgebraicGeometry.IsClosedImmersion) (F := yoneda) hjCI
  have hBase' : R.toBase = eqToHom hSpace ≫ yoneda.map j := by
    erw [← hBase, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hTransport : ∀ {F G : Schemeᵒᵖ ⥤ Type _} (h : F = G) (f : G ⟶ yoneda.obj T),
      MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion f →
      MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (eqToHom h ≫ f) := by
    rintro F _ rfl f hf
    simpa using hf
  rw [hBase']
  exact hTransport hSpace (yoneda.map j) hYon

/-- The zero section of a vector bundle, viewed as a morphism over the base scheme, is a
closed immersion of stacks. -/
theorem vectorBundleZeroSectionOver_isClosedImmersion {S : Scheme.{u}} (X : StackOver S)
    (hX : IsDeligneMumford X.X) (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E) :
    HodgeAtoms.Stack.IsClosedImmersion (vectorBundleZeroSectionOver X hX E bundle).left := by
  rw [vectorBundleZeroSectionOver_left]
  exact vectorBundleZeroSection_isClosedImmersion X hX r E bundle

end HodgeAtoms.Stack
