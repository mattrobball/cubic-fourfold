module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.Stack.twoFiberProduct

namespace HodgeAtoms.Stack

universe u

/-- Over a scheme, two cells on the factors of the product determine
a cell whose second projection is the prescribed one. -/
theorem schemeProductLiftCell
    {S : Scheme.{u}} {X Y Z : SchPseudofunctor.{u}}
    (a : X ⟶ (schemeStack S).toSchPseudofunctor)
    (b : Y ⟶ (schemeStack S).toSchPseudofunctor)
    {f g : Z ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} a b}
    (e : f ≫ fst a b ≅ g ≫ fst a b)
    (c : f ≫ snd a b ≅ g ≫ snd a b) :
    ∃ w : f ≅ g, Bicategory.whiskerRightIso w (snd a b) = c := by
  refine ⟨isoMk a b e c (schemeStack_twoCell_eq (T := S) _ _ _ _ _), ?_⟩
  apply Iso.ext
  exact homMk_whiskerRight_snd a b e.hom c.hom (schemeStack_twoCell_eq (T := S) _ _ _ _ _)

end HodgeAtoms.Stack
