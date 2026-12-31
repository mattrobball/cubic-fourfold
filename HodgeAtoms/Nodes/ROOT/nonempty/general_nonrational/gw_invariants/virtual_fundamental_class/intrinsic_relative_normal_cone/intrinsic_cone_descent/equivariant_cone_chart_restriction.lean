module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack



/-- The local equivalence and the comparison cells for the base-changed inclusion. -/
structure EquivariantConeChartRestrictionWitness
    {X C₀ N : StackInGroupoids.{0}} {B U : Scheme.{0}}
    {πC₀ : C₀.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πN : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {baseMap : X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor}
    {actC₀ : HodgeAtoms.Cones.PointedContractingA1Action X C₀ πC₀ baseMap}
    {actN : HodgeAtoms.Cones.PointedContractingA1Action X N πN baseMap}
    (incl₀ : HodgeAtoms.Cones.EquivariantMorphism actC₀ actN)
    (t : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ground : U ⟶ B) (overGround : t ≫ baseMap ≅ HodgeAtoms.schemeStackMap ground)
    {Q : StackInGroupoids.{0}}
    {πQ : Q.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    {actQ : HodgeAtoms.Cones.PointedContractingA1Action
      (schemeStack U) Q πQ (HodgeAtoms.schemeStackMap ground)}
    (eqQ : HodgeAtoms.Cones.EquivariantMorphism actQ
      (actN.pullback t (HodgeAtoms.schemeStackMap ground) overGround)) where
  eqC : HodgeAtoms.Cones.EquivariantMorphism
    (actC₀.pullback t (HodgeAtoms.schemeStackMap ground) overGround)
    (actN.pullback t (HodgeAtoms.schemeStackMap ground) overGround)
  eqLocal : HodgeAtoms.Cones.EquivariantMorphism
    (actC₀.pullback t (HodgeAtoms.schemeStackMap ground) overGround) actQ
  equivalence : Bicategory.Equivalence
    (HodgeAtoms.Stack.twoFibreProductStack πC₀ t).toSchPseudofunctor Q.toSchPseudofunctor
  left : eqC.φ ≫ TauCeti.Stack.twoFiberProduct.fst πN t ≅
    TauCeti.Stack.twoFiberProduct.fst πC₀ t ≫ incl₀.φ
  square : eqLocal.φ ≫ eqQ.φ ≅ eqC.φ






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
