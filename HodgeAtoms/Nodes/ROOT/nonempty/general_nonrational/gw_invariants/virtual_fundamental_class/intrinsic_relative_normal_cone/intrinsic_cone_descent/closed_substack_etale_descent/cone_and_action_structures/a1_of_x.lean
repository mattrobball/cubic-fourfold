module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

/-- The affine line over a stack over a scheme `S`, formed by 2-base change from `A¹_S`. -/
noncomputable def a1OfX {S : Scheme.{u}} (X : StackInGroupoids.{u})
    (πX : StackInGroupoids.Hom X (HodgeAtoms.Stack.schemeStack S)) : SchPseudofunctor.{u} :=
  TauCeti.Stack.twoFiberProduct.{u + 1, u}
    (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) πX

end HodgeAtoms.Cones
