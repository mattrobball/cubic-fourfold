module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "fst[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g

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
def overSource : Prop :=
  let eqC := w.eqC
  let left := w.left
  let coneCell := associator (fst[πC₀, t]) incl₀.φ πN ≪≫
    whiskerLeftIso (fst[πC₀, t]) incl₀.overX ≪≫ twoFibreProductComm πC₀ t
  left.hom ▷ πN ≫ coneCell.hom =
    (associator eqC.φ (fst[πN, t]) πN).hom ≫
      eqC.φ ◁ (twoFibreProductComm πN t).hom ≫
      (associator eqC.φ (snd[πN, t]) t).inv ≫
      eqC.overX.hom ▷ t

/-- The `overSource` predicate unfolds to the displayed equality of 2-cells. -/
theorem overSource_iff :
    overSource incl₀ t ground overGround eqQ w ↔
      w.left.hom ▷ πN ≫ (associator (fst[πC₀, t]) incl₀.φ πN ≪≫
          whiskerLeftIso (fst[πC₀, t]) incl₀.overX ≪≫ twoFibreProductComm πC₀ t).hom =
        (associator w.eqC.φ (fst[πN, t]) πN).hom ≫
          w.eqC.φ ◁ (twoFibreProductComm πN t).hom ≫
          (associator w.eqC.φ (snd[πN, t]) t).inv ≫
          w.eqC.overX.hom ▷ t :=
  Iff.rfl


/- The condition on `w` that its two zero-section routes agree, using the
zero-section base-change comparison isomorphisms from `pullbackComparisons`. -/



end

end EquivariantConeChartRestrictionWitness


end HodgeAtoms.Stack
