module

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe schemeLevel sheafLevel u




/-- On the total space of an affine-line action, the arrow obtained by applying a
scalar on the target and its restriction on the source. -/
def normalActionScaledArrow {S : Scheme.{u}} {X N : StackInGroupoids.{u}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (B : HodgeAtoms.Cones.PointedContractingA1Action X N π pX)
    {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) (s : Γ(y.base, ⊤)) :
    (⟨x.base, (B.m x.base (f.base.appTop s)).obj x.fiber⟩ :
        N.toSchPseudofunctor.CoGrothendieck) ⟶
      ⟨y.base, (B.m y.base s).obj y.fiber⟩ :=
  ⟨f.base, (B.m x.base (f.base.appTop s)).map f.fiber ≫
    HodgeAtoms.Cones.scalarActionPullbackAt π pX B.action f.base s
      (B.restrictSection f.base s) y.fiber⟩



universe v












end HodgeAtoms.Stack

