module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver
import all HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

universe u

/-- Forgetting the base of the bundled zero section gives the prescribed zero section. -/
@[blueprint "HodgeAtoms.Stack.vectorBundleZeroSectionOver_left"]
theorem vectorBundleZeroSectionOver_left {S : Scheme.{u}} (X : StackOver S)
    (hX : IsDeligneMumford X.X) {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E) :
    (vectorBundleZeroSectionOver X hX E bundle).left = bundle.zero := by
  rfl

end HodgeAtoms.Stack
