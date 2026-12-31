module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_restrict_group
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_public.stackActionQuotient
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The projection `[X/G] → X` obtained by extending a supplied descent of the identity
cocone of the trivial action from the slice by `StackOver.ofSliceMap`. -/
@[blueprint "trivial_action_quotient_projection"]
def trivialActionQuotientProjection {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S)
    (d : (stackActionQuotientSlicePresentation G X
      ((trivialCoherentAction (yonedaGrp.obj G) X.val).restrictGroup (yonedaGrp.map (𝟙 G)))).1 ⟶
        X.val)
    (_hd : IsTorsorQuotientCoconeEvaluation (𝟙 G) X X
      (trivialCoherentAction (yonedaGrp.obj G) X.val) (𝟙 _) d) :
    StackOver.Hom (stackActionQuotient G X (trivialCoherentAction (yonedaGrp.obj G) X.val))
      (StackOver.ofSlice X.val X.property.1 X.property.2) := by
  let A := trivialCoherentAction (yonedaGrp.obj G) X.val
  let A' := A.restrictGroup (yonedaGrp.map (𝟙 G))
  let P := stackActionQuotientSlicePresentation G X A'
  let h := stackActionQuotient_isStack G X A' P.1 P.2.val P.2.property
  let p : StackOver.Hom (stackActionQuotient G X A')
      (StackOver.ofSlice X.val X.property.1 X.property.2) :=
    StackOver.ofSliceMap h.1 X.property.1 h.2 X.property.2 d
  exact (congrArg (fun B => StackOver.Hom (stackActionQuotient G X B)
    (StackOver.ofSlice X.val X.property.1 X.property.2))
    (trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 G)) X.val)).mp p


end HodgeAtoms.Stack
