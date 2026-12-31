module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import TauCeti.CategoryTheory.Sites.Descent.Discrete

/-! # The projection of a representing algebraic space to the first factor -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The projection `X ⟶ h_U` of the algebraic space `X` representing `h_U ×_{a, G, t} h_T`, to
the first factor (the projection to the second factor `h_T` is `SpaceRep.toBase`). -/
@[expose, blueprint "def.stack_layer.users.dm_realization.v1.representation_source_projection"]
def SpaceRep.toSource {G : SchPseudofunctor.{u}} {U T : Scheme.{u}}
    {a : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep a t) :
    R.space ⟶ yoneda.obj U where
  app b := TypeCat.ofHom fun x =>
    CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv b ((R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst
  naturality b b' u := by
    ext x
    exact (CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom
      ((R.naturality u).hom.app (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst).trans
      (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj u.toLoc _)


end HodgeAtoms.Stack
