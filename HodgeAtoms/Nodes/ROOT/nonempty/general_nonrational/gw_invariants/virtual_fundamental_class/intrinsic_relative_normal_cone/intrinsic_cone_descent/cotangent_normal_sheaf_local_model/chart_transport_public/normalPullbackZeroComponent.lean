module

public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_pullback_zero_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack





/-- The zero-section comparison of an equivariant chart map after projection from
the pullback, using the zero comparison of that pullback. -/
def normalPullbackZeroComponent {S U : Scheme.{0}} {X N Q : StackInGroupoids.{0}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : HodgeAtoms.Cones.PointedContractingA1Action X N π pX)
    (u : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pU : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (over : u ≫ pX ≅ pU)
    {q : Q.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    {B : HodgeAtoms.Cones.PointedContractingA1Action (schemeStack U) Q q pU}
    (φ : HodgeAtoms.Cones.EquivariantMorphism B (A.pullback u pU over))
    (z : Q.toSchPseudofunctor.CoGrothendieck) :=
  let T := z.base
  let fst := TauCeti.Stack.twoFiberProduct.fst.{1, 0} π u
  let nZero := A.pullbackZeroProjection u pU over
  let cell := (associator B.zeroSection φ.φ fst).symm ≪≫
    whiskerRightIso φ.zeroMod fst ≪≫ nZero
  let uPoint := (q.app ⟨op T⟩).toFunctor.obj z.fiber
  let incl := Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor T
  incl.map ((Pseudofunctor.StrongTrans.isoApp cell ⟨op T⟩).hom.toNatTrans.app uPoint)










end HodgeAtoms.Stack
