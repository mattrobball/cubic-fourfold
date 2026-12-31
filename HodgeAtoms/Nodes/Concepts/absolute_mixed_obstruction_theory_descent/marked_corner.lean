module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.corner
public import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Pull a marked atlas back through the two defining fibre products
of a principal cover, retaining the equation on the projected cells. -/
theorem doublePullbackAtlas_coherence {U B Q X S D : StackInGroupoids.{u}}
    (π : U.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (s : U.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (c : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (t : S.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (q : Q.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (i : X.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (l : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (η : s ≫ t ≅ π ≫ c) (β : i ≫ q ≅ l ≫ t)
    (hη : IsTwoCartesianWithCell t c s π η)
    (hβ : IsTwoCartesianWithCell q t i l β) :
    let Z := twoFibreProductStack q c
    let z : Z.toSchPseudofunctor ⟶ B.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c
    let f : Z.toSchPseudofunctor ⟶ Q.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q c
    let P := twoFibreProductStack z π
    let v : P.toSchPseudofunctor ⟶ Z.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} z π
    let w : P.toSchPseudofunctor ⟶ U.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} z π
    let δ := twoFibreProductComm.{u, u + 1} z π
    let α := twoFibreProductComm.{u, u + 1} q c
    ∃ (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (γ : v ≫ f ≅ p ≫ i)
      (e : p ≫ l ≅ w ≫ s),
      IsTwoCartesianWithCell f i v p γ ∧ IsTwoCartesianWithCell l s p w e ∧
      ∀ V x, (q.app V).toFunctor.map (cellAt γ.hom V x) ≫
          cellAt β.hom V ((p.app V).toFunctor.obj x) ≫
          (t.app V).toFunctor.map (cellAt e.hom V x) ≫
          cellAt η.hom V ((w.app V).toFunctor.obj x) ≫
          (c.app V).toFunctor.map (cellAt δ.inv V x) =
        cellAt α.hom V ((v.app V).toFunctor.obj x) := by
  intro Z z f P v w δ α
  have hδ : IsTwoCartesianWithCell z π v w δ :=
    IsTwoCartesianWithCell.of_square (stackTwoFibreProductCartesianSquare z π)
      rfl HEq.rfl HEq.rfl HEq.rfl
  have hα : IsTwoCartesianWithCell q c f z α :=
    IsTwoCartesianWithCell.of_square (stackTwoFibreProductCartesianSquare q c)
      rfl HEq.rfl HEq.rfl HEq.rfl
  exact withCell_corner_coherence (withCell_symm hδ) hη (withCell_symm hα) hβ

end HodgeAtoms.Stack
