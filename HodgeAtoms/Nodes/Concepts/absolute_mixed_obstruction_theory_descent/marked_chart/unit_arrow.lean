module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.square_cell
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.chain
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.corner_total

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)

universe u

namespace HodgeAtoms.Stack

/-- At a corner of two pullback squares, a trivialization of the image of the point in the atlas
composes with the classifying arrow of the first fibre product to a given universal arrow. -/
theorem unitArrow_comp_classification {P Z U B Q X S D : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {v : P ⟶ Z} {w : P ⟶ U} {z : Z ⟶ B} {π : U ⟶ B} {s : U ⟶ S} {c : B ⟶ D} {t : S ⟶ D}
    {f : Z ⟶ Q} {q : Q ⟶ D} {i : X ⟶ Q} {l : X ⟶ S} {p : P ⟶ X}
    (η : s ≫ t ≅ π ≫ c) (β : i ≫ q ≅ l ≫ t) (δ : v ≫ z ≅ w ≫ π) (α : f ≫ q ≅ z ≫ c)
    (γ : v ≫ f ≅ p ≫ i) (e : p ≫ l ≅ w ≫ s)
    (h : ∀ V x, (q.app V).toFunctor.map (cellAt γ.hom V x) ≫
        cellAt β.hom V ((p.app V).toFunctor.obj x) ≫
        (t.app V).toFunctor.map (cellAt e.hom V x) ≫
        cellAt η.hom V ((w.app V).toFunctor.obj x) ≫
        (c.app V).toFunctor.map (cellAt δ.inv V x) =
      cellAt α.hom V ((v.app V).toFunctor.obj x))
    {E : Type*} [Category* E] (J : D.CoGrothendieck ⥤ E) {C₀ : E}
    (b : map c ⋙ J ⟶ (Functor.const _).obj C₀) (T : S.CoGrothendieck ⥤ E)
    (et : map t ⋙ J ≅ T) (W : Q.CoGrothendieck ⥤ E) (eQ : map q ⋙ J ≅ W)
    (ρ : map f ⋙ W ⟶ (Functor.const _).obj C₀)
    (hρ : ∀ y, ρ.app y = eQ.inv.app ((map f).obj y) ≫ J.map (coGrothendieckCellComponent α y) ≫
      b.app ((map z).obj y)) (x : P.CoGrothendieck) {a u : E}
    (m : a ⟶ W.obj ((map i).obj ((map p).obj x)))
    (κ' : W.obj ((map i).obj ((map p).obj x)) ⟶ W.obj ((map f).obj ((map v).obj x)))
    (hκ : κ' ≫ W.map (coGrothendieckCellComponent γ x) = 𝟙 _)
    (g : a ⟶ T.obj ((map l).obj ((map p).obj x)))
    (hm : m ≫ eQ.inv.app ((map i).obj ((map p).obj x)) ≫
      J.map (coGrothendieckCellComponent β ((map p).obj x)) ≫ et.hom.app ((map l).obj ((map p).obj x)) = g)
    (g₂ : T.obj ((map s).obj ((map w).obj x)) ⟶ u) (ε : u ⟶ C₀)
    (ht : J.map (coGrothendieckCellComponent η ((map w).obj x)) ≫ b.app ((map π).obj ((map w).obj x)) =
      et.hom.app ((map s).obj ((map w).obj x)) ≫ g₂ ≫ ε) :
    (m ≫ κ') ≫ ρ.app ((map v).obj x) = (g ≫ T.map (coGrothendieckCellComponent e x) ≫ g₂) ≫ ε :=
  markedCorner_chain hκ (et.inv_hom_id_app ((map s).obj ((map w).obj x))) (hρ ((map v).obj x))
    (eQ.inv.naturality (coGrothendieckCellComponent γ x))
    (coGrothendieckCellComponent_corner η β δ α γ e h J b T et x) ht hm

end HodgeAtoms.Stack
