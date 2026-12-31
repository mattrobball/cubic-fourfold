module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import TauCeti.CategoryTheory.Sites.Descent.Discrete

/-! # The projection of a representing algebraic space to the scheme `T` -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The projection `X ⟶ h_T` of the algebraic space `X` representing `F ×_G h_T`: a point
`x ∈ X(b)` goes to the `h_T`-component of the object `e_b(x)` of the categorical pullback. -/
@[blueprint "def.stack_layer.representation_projection"]
def SpaceRep.toBase {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f t) :
    R.space ⟶ yoneda.obj T where
  app b := TypeCat.ofHom fun x =>
    Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b ((R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).snd
  naturality b b' u := by
    ext x
    exact (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T)
      ((R.naturality u).hom.app (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).snd).trans
      (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj T) u.toLoc _)


end HodgeAtoms.Stack
