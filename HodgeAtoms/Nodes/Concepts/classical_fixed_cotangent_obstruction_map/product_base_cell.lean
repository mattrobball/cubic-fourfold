module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- Maps to the action product with the base can be compared on the group coordinate. -/
theorem actionProductBase_iso_of_fst {S : Scheme.{u}} {G : Over S}
    {Z : StackInGroupoids.{u}}
    (x y : Z.toSchPseudofunctor ⟶
      (groupSchemeActionProduct G ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩).X.toSchPseudofunctor)
    (e : (x ≫ actFst (G := G) (𝟙 (schemeStack S).toSchPseudofunctor) :
      Z.toSchPseudofunctor ⟶ (schemeStack G.left).toSchPseudofunctor) ≅
      y ≫ actFst (G := G) (𝟙 (schemeStack S).toSchPseudofunctor)) :
    Nonempty (x ≅ y) := by
  let f := groupToBase (G := G)
  let g := 𝟙 (schemeStack S).toSchPseudofunctor
  let t := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
  let p := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
  let c := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f g
  let liftCell (z : Z.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f g) :
      (z ≫ t) ≫ f ≅ z ≫ p :=
    (α_ z t f) ≪≫ Bicategory.whiskerLeftIso z c ≪≫ (α_ z p g).symm ≪≫ (ρ_ (z ≫ p))
  exact ⟨TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} f g e
    ((liftCell x).symm ≪≫ Bicategory.whiskerRightIso e f ≪≫ liftCell y)
    (schemeStack_twoCell_eq (T := S) _ _ _ _ _)⟩

end HodgeAtoms
