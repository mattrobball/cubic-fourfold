module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Discrete.SumsProducts
import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.AffineSpace.Ring
import HodgeAtoms.Nodes.«def».stack_layer.base_hom_property
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false

namespace RepresentedCone

attribute [local instance] CategoryTheory.uliftCategory



variable {S U : Scheme.{u}} (sU : U ⟶ S) (C : Over U)
set_option hygiene false in
local notation "L" => (AffineSpace PUnit.{u + 1} U).asOver U

/-- Apply a morphism over `U` from the relative affine-line product to the `T`-point obtained
from a global scalar section and a `T`-point of `C`. -/
@[blueprint "HodgeAtoms.Cones.RepresentedCone.scalePoint"]
def scalePoint (γ : L ⊗ C ⟶ C) (T : Scheme.{u}) (s : Γ(T, ⊤)) (x : T ⟶ C.left) :
    T ⟶ C.left :=
  let a := (AffineSpace.homAsOverEquiv (n := PUnit.{u + 1}) (Over.mk (x ≫ C.hom))).symm
    (fun _ => s)
  (lift a (Over.homMk x rfl) ≫ γ).left







end RepresentedCone

end HodgeAtoms.Cones
