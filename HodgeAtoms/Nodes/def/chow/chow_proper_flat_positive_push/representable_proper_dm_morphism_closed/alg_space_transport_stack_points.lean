module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The stack-points map induced by a map of presheaves `q : A ⟶ h_T`, read on a field-valued
point, records the class of the field point of `A` and its image under `q`. -/
@[blueprint "HodgeAtoms.Stack.stackPointsMap_apply"]
theorem stackPointsMap_apply (A : AlgSpace.{u}) {T : Scheme.{u}}
    (q : A.obj ⟶ yoneda.obj T) (S : Scheme.{u}) (hS : IsSpecOfField S)
    (M : (ofAlgSpace A).toSchPseudofunctor.obj ⟨op S⟩) :
    stackPointsMap (X := ofAlgSpace A) (Y := schemeStack T)
        (ofPresheafHom q) (Quot.mk _ ⟨S, hS, M⟩ : StackPoints (ofAlgSpace A)) =
      (Quot.mk _
        (⟨S, hS,
          (show (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩ from
            (show ULift.{u + 1} (Discrete (yoneda.obj T |>.obj (op S))) from
              ⟨⟨q.app (op S) (pt A.obj M)⟩⟩))⟩ : StackFieldPoint (schemeStack T).toSchPseudofunctor) :
        StackPoints (schemeStack T)) := by
  have h := stackPointsMap_mk (X := ofAlgSpace A) (Y := schemeStack T)
    (ofPresheafHom q : StackInGroupoids.Hom (ofAlgSpace A) (schemeStack T)) S hS M
  have h' :
      (Quot.mk _
        (⟨S, hS, ((ofPresheafHom q).app ⟨op S⟩).toFunctor.obj M⟩ :
          StackFieldPoint (schemeStack T).toSchPseudofunctor) : StackPoints (schemeStack T)) =
      (Quot.mk _
        (⟨S, hS,
          (show (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩ from
            (show ULift.{u + 1} (Discrete (yoneda.obj T |>.obj (op S))) from
              ⟨⟨q.app (op S) (pt A.obj M)⟩⟩))⟩ : StackFieldPoint (schemeStack T).toSchPseudofunctor) :
        StackPoints (schemeStack T)) := by
    congr 1
  rw [← h']
  exact h

end HodgeAtoms.Stack
