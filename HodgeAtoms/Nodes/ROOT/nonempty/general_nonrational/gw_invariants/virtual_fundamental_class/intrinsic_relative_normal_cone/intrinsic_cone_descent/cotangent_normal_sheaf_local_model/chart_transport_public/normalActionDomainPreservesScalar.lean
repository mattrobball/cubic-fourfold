module

public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalActionScalarCoordinate

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack



/-- The action-domain model preserves the affine-line coordinate along a natural
identification of the test schemes. -/
def normalActionDomainPreservesScalar {B : Scheme.{0}} {X N : StackInGroupoids.{0}}
    (π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (p : X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor)
    {D : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat}
    (model : (HodgeAtoms.Cones.actionDomain X N π p).CoGrothendieck ⥤ D.CoGrothendieck)
    (coordinate : ∀ y : D.CoGrothendieck, Γ(y.base.left, ⊤)) : Prop :=
  ∃ tests : model ⋙ Pseudofunctor.CoGrothendieck.forget D ⋙ Over.forget B ≅
      Pseudofunctor.CoGrothendieck.forget (HodgeAtoms.Cones.actionDomain X N π p),
    ∀ z, (tests.inv.app z).appTop (coordinate (model.obj z)) =
      normalActionScalarCoordinate π p z












end HodgeAtoms.Stack
