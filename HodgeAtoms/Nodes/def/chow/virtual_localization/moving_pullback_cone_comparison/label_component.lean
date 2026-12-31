module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.atlas_map_descent

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The product of the group with the atlas. -/
local notation "Prod[" G ", " F "]" => StackOver.X (groupSchemeActionProduct G F)
/-- The projection of the product to the atlas. -/
local notation "pr[" G ", " F "]" => groupSchemeActionProjectionPseudofunctor G F
/-- The points of the group over a test of the atlas. -/
local notation "Label[" G ", " F ", " x "]" =>
  Σ g, ((schemeOverStack G).toBase.app ⟨op (x).base⟩).toFunctor.obj g ≅
    ((StackOver.toBase F).app ⟨op (x).base⟩).toFunctor.obj (x).fiber
/-- The test of the product given by a point of the group. -/
local notation "pt[" G ", " F ", " x ", " g "]" =>
  (⟨(x).base, ⟨(g).1, (x).fiber, (g).2⟩⟩ :
    (Prod[G, F]).toSchPseudofunctor.CoGrothendieck)
/-- The component of the cell at a point of the group. -/
local notation "comp[" G ", " Y ", " t ", " cell ", " x ", " g "]" =>
  squareCellComponent (W := Prod[G, Y]) (F := StackOver.X Y) (Z := StackOver.X Y) (X := _)
    pr[G, Y] t pr[G, Y] t cell pt[G, Y, x, g]
/-- A composition law in a fibre holds for the arrows over the identity in the total category. -/
theorem fibre_comp_total {C : Type*} [Category* C] {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} (V : C)
    (y : Z.obj ⟨op V⟩) {a b c : y ⟶ y}
    {A B D : (⟨V, y⟩ : Z.CoGrothendieck) ⟶ (⟨V, y⟩ : Z.CoGrothendieck)}
    (hA : A = (Pseudofunctor.CoGrothendieck.ι Z V).map a)
    (hB : B = (Pseudofunctor.CoGrothendieck.ι Z V).map b)
    (hD : D = (Pseudofunctor.CoGrothendieck.ι Z V).map c) (h : c = a ≫ b) : D = A ≫ B := by
  rw [hA, hB, hD, h]
  exact (Pseudofunctor.CoGrothendieck.ι Z V).map_comp a b

/-- If the values of a cell at three points of the group over one test satisfy a composition law in
the fibre, so do the components of the cell. -/
theorem labelComponent_mul_of_fibre {S : Scheme.{u}} (G : Over S) (F : StackOver S)
    {Q : StackInGroupoids.{u}} (t : StackInGroupoids.Hom F.X Q)
    (cell : (pr[G, F] ≫ t : (Prod[G, F]).toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ pr[G, F] ≫ t)
    (x : F.X.toSchPseudofunctor.CoGrothendieck) (g h l : Label[G, F, x])
    (law : (show (t.app ⟨op x.base⟩).toFunctor.obj x.fiber ⟶
        (t.app ⟨op x.base⟩).toFunctor.obj x.fiber from
        cellAt cell.hom ⟨op x.base⟩ ⟨l.1, x.fiber, l.2⟩) =
      (show (t.app ⟨op x.base⟩).toFunctor.obj x.fiber ⟶
          (t.app ⟨op x.base⟩).toFunctor.obj x.fiber from
          cellAt cell.hom ⟨op x.base⟩ ⟨g.1, x.fiber, g.2⟩) ≫
        (show (t.app ⟨op x.base⟩).toFunctor.obj x.fiber ⟶
            (t.app ⟨op x.base⟩).toFunctor.obj x.fiber from
          cellAt cell.hom ⟨op x.base⟩ ⟨h.1, x.fiber, h.2⟩)) :
    comp[G, F, t, cell, x, l] = comp[G, F, t, cell, x, g] ≫ comp[G, F, t, cell, x, h] :=
  fibre_comp_total (Z := Q.toSchPseudofunctor) x.base
    ((t.app ⟨op x.base⟩).toFunctor.obj x.fiber)
    (squareCellComponent_eq_fibre _ _ _ cell pt[G, F, x, g])
    (squareCellComponent_eq_fibre _ _ _ cell pt[G, F, x, h])
    (squareCellComponent_eq_fibre _ _ _ cell pt[G, F, x, l]) law

end HodgeAtoms.Stack
