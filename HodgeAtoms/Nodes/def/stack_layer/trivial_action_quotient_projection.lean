module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_unique
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- The projections constructed from two descents of the identity cocone have isomorphic
underlying strong transformations. -/
theorem trivialActionQuotientProjection_unique {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S)
    {d d' : (stackActionQuotientSlicePresentation G X
      ((trivialCoherentAction (yonedaGrp.obj G) X.val).restrictGroup (yonedaGrp.map (𝟙 G)))).1 ⟶
        X.val}
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 G) X X
      (trivialCoherentAction (yonedaGrp.obj G) X.val) (𝟙 _) d)
    (hd' : IsTorsorQuotientCoconeEvaluation (𝟙 G) X X
      (trivialCoherentAction (yonedaGrp.obj G) X.val) (𝟙 _) d') :
    let Q : TauCeti.AlgebraicGeometry.StackInGroupoids :=
      (stackActionQuotient G X (trivialCoherentAction (yonedaGrp.obj G) X.val)).X
    let Y : TauCeti.AlgebraicGeometry.StackInGroupoids :=
      (StackOver.ofSlice X.val X.property.1 X.property.2).X
    let a : Q.toSchPseudofunctor ⟶ Y.toSchPseudofunctor :=
      (trivialActionQuotientProjection G X d hd).left
    let b : Q.toSchPseudofunctor ⟶ Y.toSchPseudofunctor :=
      (trivialActionQuotientProjection G X d' hd').left
    Nonempty (a ≅ b) := by
  let A := trivialCoherentAction (yonedaGrp.obj G) X.val
  let A' := A.restrictGroup (yonedaGrp.map (𝟙 G))
  let P := stackActionQuotientSlicePresentation G X A'
  let h := stackActionQuotient_isStack G X A' P.1 P.2.val P.2.property
  obtain ⟨e, he⟩ := hd.existsIso hd'
  have compare (B : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) (hB : A' = B) :
      let C := fun B => StackOver.Hom (stackActionQuotient G X B)
        (StackOver.ofSlice X.val X.property.1 X.property.2)
      let Q : TauCeti.AlgebraicGeometry.StackInGroupoids := (stackActionQuotient G X B).X
      let Y : TauCeti.AlgebraicGeometry.StackInGroupoids :=
        (StackOver.ofSlice X.val X.property.1 X.property.2).X
      let a : Q.toSchPseudofunctor ⟶ Y.toSchPseudofunctor :=
        ((congrArg C hB).mp (StackOver.ofSliceMap h.1 X.property.1 h.2 X.property.2 d)).left
      let b : Q.toSchPseudofunctor ⟶ Y.toSchPseudofunctor :=
        ((congrArg C hB).mp (StackOver.ofSliceMap h.1 X.property.1 h.2 X.property.2 d')).left
      Nonempty (a ≅ b) := by
    subst B
    exact StackOver.ofSliceMap_congr h.1 X.property.1 h.2 X.property.2 d d' e he
  exact compare A (trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 G)) X.val)

end HodgeAtoms.Stack
