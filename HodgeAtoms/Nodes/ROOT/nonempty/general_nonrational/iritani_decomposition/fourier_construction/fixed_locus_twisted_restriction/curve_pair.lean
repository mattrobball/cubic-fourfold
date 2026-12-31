module
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.transport
public import HodgeAtoms.Nodes.Concepts.dm_action_cartesian_squares
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_transport_point
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u

set_option quotPrecheck false
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pr[" G "," M "]" => groupSchemeActionProjectionPseudofunctor G M

/-- A pair of prescribed maps on the coordinates of a universal curve
lifts to a cell provided the two structure isomorphisms intertwine them. -/
theorem bigJFixed_curve_pair {M B C Z : StackInGroupoids.{u}}
    (g : M.toSchPseudofunctor ⟶ B.toSchPseudofunctor) (q : C.toSchPseudofunctor ⟶ B.toSchPseudofunctor) :
    let X := twoFibreProductStack g q
    let π : X.toSchPseudofunctor ⟶ M.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst g q
    let ρ : X.toSchPseudofunctor ⟶ C.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.snd g q
    let t := TauCeti.Stack.twoFiberProduct.iso.{u+1,u} g q
    ∀ (φ ψ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (E : Cell[Z,M;φ.vcomp π,ψ.vcomp π]) (D : Cell[Z,C;φ.vcomp ρ,ψ.vcomp ρ]),
      (∀ V x, (g.app V).toFunctor.map (cellAt E.hom V x) ≫ cellAt t.hom V ((ψ.app V).toFunctor.obj x) =
        cellAt t.hom V ((φ.app V).toFunctor.obj x) ≫ (q.app V).toFunctor.map (cellAt D.hom V x)) →
      ∃ e : Cell[Z,X;φ,ψ], e.hom ▷ π = E.hom ∧ e.hom ▷ ρ = D.hom := by
  intro X π ρ t φ ψ E D hd
  have h : IsTwoCartesianWithCell (F := M) (X := B) (F' := X) (X' := C) g q π ρ t :=
    IsTwoCartesianWithCell.of_square (stackTwoFibreProductCartesianSquare g q) rfl HEq.rfl HEq.rfl HEq.rfl
  obtain ⟨e,he⟩ := exists_two_cell_of_withCell h (v := φ) (v' := ψ) E.hom D.hom hd
  refine ⟨e,?_,?_⟩
  · ext V x
    exact (he V x).1
  · ext V x
    exact (he V x).2

end HodgeAtoms
