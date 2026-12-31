module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack


set_option quotPrecheck false in
local notation "snd[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g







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

set_option cleanup.letToHave false in
/-- Predicate on a chart restriction witness: its second invertible cell `square` obeys the
two pasting equalities over the chart scheme and along the pulled-back zero section. The first
equality compares `square` whiskered by the projection to `U` and then by `eqC.overX` with the
associator followed by the `eqQ.overX` and `eqLocal.overX` comparisons. The second compares
the zero-section whiskering of `square` followed by `eqC.zeroMod` with the inverse associator,
`eqLocal.zeroMod` whiskered by `eqQ.φ`, and `eqQ.zeroMod`. -/
def squareOverSourceAndZero : Prop :=
  let eqC := w.eqC
  let eqLocal := w.eqLocal
  let square := w.square
  let actCpull := actC₀.pullback t (HodgeAtoms.schemeStackMap ground) overGround
  whiskerRightIso square (snd[πN, t]) ≪≫ eqC.overX =
    associator eqLocal.φ eqQ.φ (snd[πN, t]) ≪≫
      whiskerLeftIso eqLocal.φ eqQ.overX ≪≫ eqLocal.overX ∧
  whiskerLeftIso actCpull.zeroSection square ≪≫ eqC.zeroMod =
    (associator actCpull.zeroSection eqLocal.φ eqQ.φ).symm ≪≫
      whiskerRightIso eqLocal.zeroMod eqQ.φ ≪≫ eqQ.zeroMod

/- The condition on `w` that its two zero-section routes agree, using the
zero-section base-change comparison isomorphisms from `pullbackComparisons`. -/



end

end EquivariantConeChartRestrictionWitness


end HodgeAtoms.Stack
