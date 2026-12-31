module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_action_lift_data_canonical

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Scalar comparison with the first projection of a pointed action pullback: the canonical
projection comparison `pullbackActionProjectionCanonical`, built componentwise from the
canonical two-fibre-product lifts of the old action. -/
def pointedPullbackScalarProjection.{u} {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : HodgeAtoms.Cones.PointedContractingA1Action X Z q p)
    (t : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ground : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (overGround : t ≫ p ≅ ground)
    (T : Scheme.{u}) (s : Γ(T, ⊤)) :
    let first := ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t).app ⟨op T⟩).toFunctor
    (A.pullback t ground overGround).m T s ⋙ first ≅ first ⋙ A.m T s := by
  exact A.pullbackActionProjectionCanonical t ground overGround T s

namespace EquivariantConeChartRestrictionWitness

section


/- The predicate that the two induced 2-cells from `(eqC.φ ≫ fst[πN, t]) ≫ πN`
to `snd[πC₀, t] ≫ t` agree. The first uses `w.left`, the base comparison of
`incl₀`, and the commutation modification for `C₀ ×_X U`; the second uses the
commutation modification for `N ×_X U` and `eqC.overX`. -/


/- The condition on `w` that its two zero-section routes agree, using the
zero-section base-change comparison isomorphisms from `pullbackComparisons`. -/



end

end EquivariantConeChartRestrictionWitness


end HodgeAtoms.Stack
