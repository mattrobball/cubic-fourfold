module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

/-- The absolute theory on a torus stack uses its classifying morphism as the
relative morphism of quotients, over the identity of the classifying stack. -/
@[blueprint "absolute_edidin_graham_mixed_spaces"]
def absoluteEdidinGrahamMixedSpaces {k : Type u} [Field k] {r : ℕ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) : EdidinGrahamRelativeMixedSpaces q where
  base := _
  baseAction := 𝟙 (StackOver.toOver _)
  map := q
  overBT := Bicategory.rightUnitor (B := SchPseudofunctor.{u}) q.left

end HodgeAtoms.Stack
