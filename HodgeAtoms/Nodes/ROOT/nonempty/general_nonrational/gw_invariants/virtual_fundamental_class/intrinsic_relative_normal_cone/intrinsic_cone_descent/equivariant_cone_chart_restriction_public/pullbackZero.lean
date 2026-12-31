module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_pullback_zero_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "fst[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g








namespace EquivariantConeChartRestrictionWitness

section

variable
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
      (actN.pullback t (HodgeAtoms.schemeStackMap ground) overGround))
    (w : EquivariantConeChartRestrictionWitness incl₀ t ground overGround eqQ)

/- The predicate that the two induced 2-cells from `(eqC.φ ≫ fst[πN, t]) ≫ πN`
to `snd[πC₀, t] ≫ t` agree. The first uses `w.left`, the base comparison of
`incl₀`, and the commutation modification for `C₀ ×_X U`; the second uses the
commutation modification for `N ×_X U` and `eqC.overX`. -/


/- The condition on `w` that its two zero-section routes agree, using the
zero-section base-change comparison isomorphisms from `pullbackComparisons`. -/
set_option cleanup.letToHave false in
def pullbackZero : Prop :=
  let eqC := w.eqC
  let left := w.left
  let actCpull := actC₀.pullback t (HodgeAtoms.schemeStackMap ground) overGround
  (let zeroC := actC₀.pullbackZeroProjection t
      (HodgeAtoms.schemeStackMap ground) overGround
   let zeroN := actN.pullbackZeroProjection t
      (HodgeAtoms.schemeStackMap ground) overGround
   let ρC := fst[πC₀, t]
   let ρN := fst[πN, t]
   (associator actCpull.zeroSection eqC.φ ρN).symm ≪≫
       whiskerRightIso eqC.zeroMod ρN ≪≫ zeroN =
     whiskerLeftIso actCpull.zeroSection left ≪≫
       (associator actCpull.zeroSection ρC incl₀.φ).symm ≪≫
       whiskerRightIso zeroC incl₀.φ ≪≫
       associator t actC₀.zeroSection incl₀.φ ≪≫
       whiskerLeftIso t incl₀.zeroMod)



end

end EquivariantConeChartRestrictionWitness


end HodgeAtoms.Stack
