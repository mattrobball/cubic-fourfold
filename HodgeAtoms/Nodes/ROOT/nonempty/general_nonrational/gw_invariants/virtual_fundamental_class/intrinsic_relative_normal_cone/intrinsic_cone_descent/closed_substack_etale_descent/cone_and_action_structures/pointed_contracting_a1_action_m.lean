module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

/-- Action by an arbitrary scalar function on the test fibre `Z(T)`. -/
noncomputable def PointedContractingA1Action.m {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    {πZ : StackInGroupoids.Hom Z X}
    {πX : StackInGroupoids.Hom X (HodgeAtoms.Stack.schemeStack S)}
    (A : PointedContractingA1Action X Z πZ πX) (T : Scheme.{u}) (s : Γ(T, ⊤)) :
    Z.toSchPseudofunctor.obj ⟨op T⟩ ⥤ Z.toSchPseudofunctor.obj ⟨op T⟩ :=
  scalarSectionOnTest πZ πX T s ⋙ (A.action.app ⟨op T⟩).toFunctor

end HodgeAtoms.Cones
