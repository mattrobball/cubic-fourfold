module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.atlas_map_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.cell_conjugation

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
/-- The projection of the product of the group with the stack. -/
local notation "pr[" T ", " F "]" =>
  groupSchemeActionProjectionPseudofunctor (Grp.X T) (OnBase F)
/-- The atlas of the quotient by the trivial action. -/
local notation "atlas[" G ", " F "]" => CommaMorphism.left
  (stackActionQuotientAtlasMap G F (trivialCoherentAction (yonedaGrp.obj G) (F).val))
/-- The points of the group over a test of the stack. -/
local notation "Label[" T ", " F ", " x "]" =>
  Σ g, ((schemeOverStack (Grp.X T)).toBase.app ⟨op (x).base⟩).toFunctor.obj g ≅
    ((StackOver.toBase (OnBase F)).app ⟨op (x).base⟩).toFunctor.obj (x).fiber
/-- The test of the product given by a point of the group. -/
local notation "pt[" T ", " F ", " x ", " g "]" =>
  (⟨(x).base, ⟨(g).1, (x).fiber, (g).2⟩⟩ :
    (StackOver.X (groupSchemeActionProduct (Grp.X T) (OnBase F))).toSchPseudofunctor.CoGrothendieck)
/-- The component of the cell at a point of the group. -/
local notation "comp[" G ", " T ", " Y ", " cell ", " x ", " g "]" =>
  squareCellComponent (W := StackOver.X (groupSchemeActionProduct (Grp.X T) (OnBase Y)))
    (F := StackOver.X (OnBase Y)) (Z := StackOver.X (OnBase Y))
    (X := StackOver.X (stackActionQuotient G Y (trivialCoherentAction (yonedaGrp.obj G) (Y).val)))
    pr[T, Y] atlas[G, Y] pr[T, Y] atlas[G, Y] cell pt[T, Y, x, g]
/-- The group element of a point of the group. -/
local notation "elt[" F ", " x ", " g "]" =>
  sliceExtensionActionGroupPoint (F).property.1 (F).property.2 (x).base ⟨(g).1, (x).fiber, (g).2⟩

/-- Endomorphisms in a fibre which are conjugate to endomorphisms with a composition law satisfy
the same law. -/
theorem fibre_comp_of_conjugation {A B : Type*} [Category* A] [Category* B] {p : A ⥤ B} {b : B}
    {X : p.Fiber b} {L : A} (c : X.val ≅ L) (f g h : X ⟶ X) (f' g' h' : L ⟶ L)
    (hf : f.val ≫ c.hom = c.hom ≫ f') (hg : g.val ≫ c.hom = c.hom ≫ g')
    (hh : h.val ≫ c.hom = c.hom ≫ h') (e : h' = f' ≫ g') : h = f ≫ g := by
  apply Functor.Fiber.hom_ext
  apply (cancel_mono c.hom).mp
  subst e
  refine hh.trans ?_
  change c.hom ≫ f' ≫ g' = (f.val ≫ g.val) ≫ c.hom
  rw [Category.assoc, hg, ← Category.assoc, ← Category.assoc, hf]

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] (F : FppfSliceStack S) (T : Grp (Over S)) (e : T ≅ G)
  (w : StackActionQuotientLabelledCellWitness G F T e pr[T, F]
    (trivialDmStackGroupAction T F).smul rfl rfl)
  (cell : (pr[T, F] ≫ atlas[G, F] :
    (groupSchemeActionProduct T.X (OnBase F)).X.toSchPseudofunctor ⟶
      (stackActionQuotient G F (trivialCoherentAction (yonedaGrp.obj G)
        F.val)).X.toSchPseudofunctor) ≅ pr[T, F] ≫ atlas[G, F])
  (hcell : HEq cell w.cell)

include hcell

/-- The labelled cell of the quotient by a trivial action is the identity at the unit. -/
theorem labelledCell_component_one (x : (OnBase F).X.toSchPseudofunctor.CoGrothendieck)
    (g : Label[T, F, x]) (hg : elt[F, x, g] = 1) :
    comp[G, T, F, cell, x, g] =
      𝟙 ((Pseudofunctor.CoGrothendieck.map atlas[G, F]).obj x) := by
  obtain ⟨L, c, l, h1, -, h⟩ := exists_labelledCell_conjugation G F T e w cell hcell x.base x.fiber
  have hg' := h g.1 g.2
  rw [show l _ = 𝟙 L from (congrArg l hg).trans h1, Category.comp_id] at hg'
  have he : cellAt cell.hom ⟨op x.base⟩ ⟨g.1, x.fiber, g.2⟩ =
      𝟙 (((atlas[G, F]).app ⟨op x.base⟩).toFunctor.obj x.fiber) := by
    apply Functor.Fiber.hom_ext
    exact (cancel_mono c.hom).mp (hg'.trans (Category.id_comp _).symm)
  refine (squareCellComponent_eq_fibre _ _ _ cell pt[T, F, x, g]).trans ?_
  exact (congrArg (Pseudofunctor.CoGrothendieck.ι _ x.base).map he).trans
    ((Pseudofunctor.CoGrothendieck.ι _ x.base).map_id _)

/-- The labelled cell of the quotient by a trivial action is antimultiplicative on the fibre over a
test. -/
theorem labelledCell_fibre_mul (V : Scheme.{u}) (s : (OnBase F).X.toSchPseudofunctor.obj ⟨op V⟩)
    (g h l : Σ g, ((schemeOverStack (Grp.X T)).toBase.app ⟨op V⟩).toFunctor.obj g ≅
      ((StackOver.toBase (OnBase F)).app ⟨op V⟩).toFunctor.obj s)
    (hl : sliceExtensionActionGroupPoint F.property.1 F.property.2 V ⟨l.1, s, l.2⟩ =
      sliceExtensionActionGroupPoint F.property.1 F.property.2 V ⟨h.1, s, h.2⟩ *
        sliceExtensionActionGroupPoint F.property.1 F.property.2 V ⟨g.1, s, g.2⟩) :
    (show ((atlas[G, F]).app ⟨op V⟩).toFunctor.obj s ⟶
        ((atlas[G, F]).app ⟨op V⟩).toFunctor.obj s from
      cellAt cell.hom ⟨op V⟩ ⟨l.1, s, l.2⟩) =
      (show ((atlas[G, F]).app ⟨op V⟩).toFunctor.obj s ⟶
          ((atlas[G, F]).app ⟨op V⟩).toFunctor.obj s from
        cellAt cell.hom ⟨op V⟩ ⟨g.1, s, g.2⟩) ≫
        (show ((atlas[G, F]).app ⟨op V⟩).toFunctor.obj s ⟶
            ((atlas[G, F]).app ⟨op V⟩).toFunctor.obj s from
          cellAt cell.hom ⟨op V⟩ ⟨h.1, s, h.2⟩) := by
  obtain ⟨L, c, k, -, h2, H⟩ := exists_labelledCell_conjugation G F T e w cell hcell V s
  exact fibre_comp_of_conjugation c _ _ _ _ _ _ (H g.1 g.2) (H h.1 h.2) (H l.1 l.2)
    ((congrArg k hl).trans (h2 _ _))

end HodgeAtoms
