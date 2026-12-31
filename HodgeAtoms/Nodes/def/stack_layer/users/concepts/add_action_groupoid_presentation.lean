module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped MonoidalCategory AddMonObj

namespace HodgeAtoms.Stack

universe u

/-- The additive action groupoid of `G` on `C` identifies with the Čech groupoid of the map
represented by `ξ`. The universal arrow gives a bijection on arrows with prescribed endpoints
on every test scheme and preserves identities and composition. -/
@[blueprint "add_action_groupoid_presentation"]
def IsAddActionGroupoidPresentation {U : Scheme.{u}} (G C : Over U)
    [AddGrpObj G] [AddModObj G C] (X : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
    (ξ : X.obj (.mk (op C.left))) : Prop :=
  let s := (snd G C).left
  let a := AddModObj.vadd (M := G) (X := C)
  let fibreObject {T : Scheme.{u}} (x : T ⟶ C.left) := (X.map x.op.toLoc).toFunctor.obj ξ
  ∃ α : fibreObject s ⟶ fibreObject a.left,
    (∀ (T : Scheme.{u}) (x y : T ⟶ C.left),
      Function.Bijective (fun g : {g : T ⟶ (G ⊗ C).left // g ≫ s = x ∧ g ≫ a.left = y} =>
        pullHom α g.1 x y g.2.1 g.2.2)) ∧
    (let arrow (T : Over U) (g : T ⟶ G) (x : T ⟶ C) :=
       pullHom α (lift g x).left x.left (lift g x ≫ a).left
         (congrArg (fun f : T ⟶ C => f.left) (lift_snd g x)) rfl
     (∀ (T : Over U) (x : T ⟶ C), HEq (arrow T 0 x) (𝟙 (fibreObject x.left))) ∧
     (∀ (T : Over U) (x : T ⟶ C) (g h : T ⟶ G),
       HEq (arrow T (h + g) x) (arrow T g x ≫ arrow T h (lift g x ≫ a))))

end HodgeAtoms.Stack
