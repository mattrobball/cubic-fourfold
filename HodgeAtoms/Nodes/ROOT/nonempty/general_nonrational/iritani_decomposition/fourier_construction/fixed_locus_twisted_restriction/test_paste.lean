module
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.two_cartesian_square_paste_exact
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.DmSquare
universe u
set_option backward.isDefEq.respectTransparency false
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- Transport a Cartesian cell along a change of the test map, recording the
pointwise component used to transport the marking. -/
theorem bigJFixed_test_bottom {A B C D : StackInGroupoids.{u}}
    {p : St[B] ⟶ St[D]} {l t : St[C] ⟶ St[D]} {v : St[A] ⟶ St[B]} {s : St[A] ⟶ St[C]}
    {c : v ≫ p ≅ s ≫ l}
    (h : IsTwoCartesianWithCell (F := B) (X := D) (F' := A) (X' := C) p l v s c)
    (e : l ≅ t) :
    ∃ d : v ≫ p ≅ s ≫ t,
      IsTwoCartesianWithCell (F := B) (X := D) (F' := A) (X' := C) p t v s d ∧
      ∀ V x, cellAt d.hom V x = cellAt c.hom V x ≫ cellAt e.hom V ((s.app V).toFunctor.obj x) := by
  let d := c ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) s e
  have hd : ∀ V x, cellAt d.hom V x = cellAt c.hom V x ≫
      cellAt e.hom V ((s.app V).toFunctor.obj x) := by
    intro V x
    unfold d
    rw [cellAt_trans_hom, cellAt_whiskerLeftIso_hom]
  obtain ⟨faith,full,surj⟩ := isTwoCartesianWithCell_iff_points.mp h
  refine ⟨d, isTwoCartesianWithCell_iff_points.mpr ⟨faith,?_,?_⟩, hd⟩
  · intro V x y a b hab
    apply full V x y a b
    have hi := (D.isGroupoid V.as.unop).all_isIso (cellAt e.hom V ((s.app V).toFunctor.obj y))
    rw [hd, hd, Category.assoc, ← (e.hom.as.app V).toNatTrans.naturality b,
      ← Category.assoc, ← Category.assoc, cancel_mono] at hab
    exact hab
  · intro V x y θ
    have hi := (D.isGroupoid V.as.unop).all_isIso (cellAt e.hom V y)
    obtain ⟨w,a,b,hab⟩ := surj V x y (θ ≫ inv (cellAt e.hom V y))
    refine ⟨w,a,b,?_⟩
    rw [hd, Category.assoc, ← (e.hom.as.app V).toNatTrans.naturality b,
      ← Category.assoc, ← hab, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Paste Cartesian curve charts with the induced map on points. -/
theorem bigJFixed_test_paste {A A' B C C' D : StackInGroupoids.{u}}
    {v : St[A] ⟶ St[B]} {s : St[A] ⟶ St[C]} {p : St[B] ⟶ St[D]} {t : St[C] ⟶ St[D]}
    {f : St[A'] ⟶ St[A]} {g : St[A'] ⟶ St[C']} {w : St[C'] ⟶ St[C]}
    {c : v ≫ p ≅ s ≫ t} {b : f ≫ s ≅ g ≫ w}
    (h : IsTwoCartesianWithCell (F := B) (X := D) (F' := A) (X' := C) p t v s c)
    (k : IsTwoCartesianWithCell (F := A) (X := C) (F' := A') (X' := C') s w f g b) :
    ∃ d : (f ≫ v) ≫ p ≅ g ≫ (w ≫ t),
      IsTwoCartesianWithCell (F := B) (X := D) (F' := A') (X' := C') p (w ≫ t) (f ≫ v) g d ∧
      ∀ V x, cellAt d.hom V x = cellAt c.hom V ((f.app V).toFunctor.obj x) ≫
        (t.app V).toFunctor.map (cellAt b.hom V x) := by
  obtain ⟨sq,hA,hv,hs,hc⟩ := h.exists_square
  obtain ⟨sq',hA',hf,hg,hb⟩ := k.exists_square
  obtain ⟨r,hr,hr₁,hr₂,hr₃⟩ := twoCartesianSquare_paste_exact
    (A := A) (A' := A') (B := B) (C := C) (C' := C') (D := D)
    (top := v) (left := s) (mA := f) (left' := g)
    sq hA hv hs sq' hA' hf hg c hc b hb
  refine ⟨_, IsTwoCartesianWithCell.of_square r hr hr₁ hr₂ hr₃, ?_⟩
  intro V x
  simp only [cellAt_trans_hom, cellAt_whiskerLeftIso_hom, cellAt_whiskerRightIso_hom,
    cellAt_associator_hom, Iso.symm_hom, cellAt_associator_inv, Category.id_comp]
  erw [Category.id_comp, Category.comp_id]
end HodgeAtoms.Stack
