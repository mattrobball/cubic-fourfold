module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Evaluating the inverse of the stack Yoneda equivalence `StackInGroupoids.yonedaEquiv T Z`
at an object `y : Z(T)` and a scheme morphism `g : S ⟶ T` yields the pullback of `y` along `g`. -/
@[blueprint "def.stack_layer.yoneda_equiv_inverse_obj"]
theorem yonedaEquiv_inverse_obj (T S : Scheme.{u}) (Z : StackInGroupoids.{u})
    (y : Z.toSchPseudofunctor.obj ⟨op T⟩) (g : S ⟶ T) :
    (((StackInGroupoids.yonedaEquiv T Z).inverse.obj y).app ⟨op S⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩) =
      (Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y := by
  have hObjFun := congrArg (fun e => e.obj y)
    (StackInGroupoids.yonedaEquiv_inverse T Z)
  have hObj : (StackInGroupoids.yonedaEquiv T Z).inverse.obj y =
      CategoryTheory.Pseudofunctor.yonedaPullbackObj Z.toSchPseudofunctor T y := by
    simpa only [CategoryTheory.Pseudofunctor.yonedaPullback] using hObjFun
  rw [hObj]
  change ((CategoryTheory.Pseudofunctor.yonedaPullbackObj Z.toSchPseudofunctor T y).app
      ⟨op S⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩) =
    (Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y
  rw [CategoryTheory.Pseudofunctor.yonedaPullbackObj_app]
  simp [CategoryTheory.Pseudofunctor.yonedaPullbackApp]

end HodgeAtoms.Stack
