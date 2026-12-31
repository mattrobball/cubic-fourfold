module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
variable {Q : StackOver (Spec (CommRingCat.of k))}
variable (a : EdidinGrahamStablePair (K := k) r v d)
variable (q : StackOver.Hom Q (quotientStackOver
  (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))) (Over.mk (𝟙 (Spec (CommRingCat.of k))))))

/-- The first projection on the base change of the good pair's own torsor. -/
@[blueprint "good_pair_principal_projection"]
def EdidinGrahamStablePair.principalProjection :
    StackOver.Hom (a.principalCover q) (a.mixed q) :=
  StackOver.twoFibreProductFst (StackOver.twoFibreProductSnd q a.classifying) _

end HodgeAtoms.Stack
