module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

/-- The pullback comparison of a scalar action at an object is the action applied to the
section comparison, followed by the restriction cell of the action. -/
theorem scalarActionPullbackAt_eq {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom Z X) (p : StackInGroupoids.Hom X (schemeStack S))
    (γ : actionDomain X Z q p ⟶ Z.toSchPseudofunctor)
    {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
    (comparison : (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙
        scalarSectionOnTest q p T' (f.appTop s) ≅
      scalarSectionOnTest q p T s ⋙ ((actionDomain X Z q p).map f.op.toLoc).toFunctor)
    (z : Z.toSchPseudofunctor.obj ⟨op T⟩) :
    scalarActionPullbackAt q p γ f s comparison z =
      (γ.app ⟨op T'⟩).toFunctor.map (comparison.hom.app z) ≫
        (γ.naturality f.op.toLoc).hom.toNatTrans.app ((scalarSectionOnTest q p T s).obj z) :=
  rfl

end HodgeAtoms.Cones
