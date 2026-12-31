module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.a1_of_x

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

/-- The action domain `A¹_X ×_X Z` of a map of stacks over a scheme `S`. -/
noncomputable def actionDomain {S : Scheme.{u}} (X Z : StackInGroupoids.{u})
    (πZ : StackInGroupoids.Hom Z X)
    (πX : StackInGroupoids.Hom X (HodgeAtoms.Stack.schemeStack S)) : SchPseudofunctor.{u} :=
  TauCeti.Stack.twoFiberProduct.{u + 1, u}
    (F := a1OfX X πX)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) πX) πZ

end HodgeAtoms.Cones
