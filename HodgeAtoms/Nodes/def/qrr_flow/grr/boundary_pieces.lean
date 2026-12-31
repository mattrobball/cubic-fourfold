module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_closed
import Mathlib.AlgebraicGeometry.Morphisms.Finite

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "Fam(" p "," m ")" => Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor p m)

/-- The piece isomorphisms of a compatible isomorphism of glued families come from arrows of the
pieces, over the displayed composites of base maps. -/
theorem qrrGluedLeftArrow
    {S Y : Scheme.{0}} {sY : Y ⟶ S} {n₁ n₂ k : ℕ}
    {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {a₁ a₁' : Fam(sY,n₁)} {a₂ a₂' : Fam(sY,n₂)} {a a' : Fam(sY,k)}
    (g : OneNodeGlued i₁ i₂ e a₁ a₂ a) (g' : OneNodeGlued i₁ i₂ e a₁' a₂' a')
    (f : a ≅ a')
    (l : a₁.fiber.of.obj.curve.total ≅ a₁'.fiber.of.obj.curve.total)
    (r : a₂.fiber.of.obj.curve.total ≅ a₂'.fiber.of.obj.curve.total)
    (hl : l.hom ≫ g'.left = g.left ≫ markedMapCurveMap f.hom)
    (hr : r.hom ≫ g'.right = g.right ≫ markedMapCurveMap f.hom)
    (hn : g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁ ≫ g.left ≫ markedMapCurveMap f.hom =
      f.hom.base.left ≫ g'.baseLeft.inv.left ≫ a₁'.fiber.of.obj.curve.marking i₁ ≫ g'.left) :
    (∃ u : a₁ ⟶ a₁', u.base = g.baseLeft.hom ≫ f.hom.base ≫ g'.baseLeft.inv ∧
      markedMapCurveMap u = l.hom) ∧
    (∃ u : a₂ ⟶ a₂', u.base = g.baseRight.hom ≫ f.hom.base ≫ g'.baseRight.inv ∧
      markedMapCurveMap u = r.hom) := by
  have hIdL : g.baseLeft.hom.left ≫ g.baseLeft.inv.left = 𝟙 _ :=
    congrArg (·.left) g.baseLeft.hom_inv_id
  have hIdL' : g'.baseLeft.inv.left ≫ g'.baseLeft.hom.left = 𝟙 _ :=
    congrArg (·.left) g'.baseLeft.inv_hom_id
  have hIdR : g.baseRight.hom.left ≫ g.baseRight.inv.left = 𝟙 _ :=
    congrArg (·.left) g.baseRight.hom_inv_id
  have hIdR' : g'.baseRight.inv.left ≫ g'.baseRight.hom.left = 𝟙 _ :=
    congrArg (·.left) g'.baseRight.inv_hom_id
  haveI : IsIso g.baseLeft.hom.left := ((Over.forget S).mapIso g.baseLeft).isIso_hom
  haveI : IsIso g'.baseLeft.hom.left := ((Over.forget S).mapIso g'.baseLeft).isIso_hom
  haveI : IsIso g'.baseLeft.inv.left := ((Over.forget S).mapIso g'.baseLeft).isIso_inv
  haveI : IsIso g.baseRight.hom.left := ((Over.forget S).mapIso g.baseRight).isIso_hom
  haveI : IsIso g'.baseRight.hom.left := ((Over.forget S).mapIso g'.baseRight).isIso_hom
  haveI : IsIso g'.baseRight.inv.left := ((Over.forget S).mapIso g'.baseRight).isIso_inv
  haveI : IsIso f.hom.base.left := by
    haveI : IsIso f.hom.base := by
      rw [← Pseudofunctor.CoGrothendieck.forget_map]
      infer_instance
    have h2 := CategoryTheory.Functor.map_isIso (Over.forget S) f.hom.base
    exact h2
  haveI : Mono g'.left := ((IsClosedImmersion.iff_isFinite_and_mono _).mp g'.closed.2.1).2
  haveI : Mono g'.right := ((IsClosedImmersion.iff_isFinite_and_mono _).mp g'.closed.2.2).2
  obtain ⟨hFw, hFmark, hFmap⟩ := markedMapCurveMap_cartesian f.hom
  -- Left piece: base equation, cartesian square, marks, map to Y.
  have hbaseL : l.hom ≫ a₁'.fiber.of.obj.curve.toBase =
      a₁.fiber.of.obj.curve.toBase ≫ (g.baseLeft.hom ≫ f.hom.base ≫ g'.baseLeft.inv).left := by
    rw [← cancel_mono g'.baseLeft.hom.left]
    simp only [Over.comp_left, Category.assoc]
    rw [← g'.left_base, ← Category.assoc l.hom g'.left a'.fiber.of.obj.curve.toBase, hl,
      Category.assoc, hFw.w, ← Category.assoc g.left a.fiber.of.obj.curve.toBase
        f.hom.base.left, g.left_base]
    simp only [Category.assoc]
    rw [show g'.baseLeft.inv.left ≫ g'.baseLeft.hom.left = 𝟙 _ from
      congrArg (·.left) g'.baseLeft.inv_hom_id, Category.comp_id]
  haveI : IsIso (g.baseLeft.hom ≫ f.hom.base ≫ g'.baseLeft.inv).left := by
    rw [Over.comp_left, Over.comp_left]
    infer_instance
  have hbL : IsPullback l.hom a₁.fiber.of.obj.curve.toBase a₁'.fiber.of.obj.curve.toBase
      (g.baseLeft.hom ≫ f.hom.base ≫ g'.baseLeft.inv).left :=
    IsPullback.of_horiz_isIso ⟨hbaseL⟩
  have hmL : ∀ i, a₁.fiber.of.obj.curve.marking i ≫ l.hom =
      (g.baseLeft.hom ≫ f.hom.base ≫ g'.baseLeft.inv).left ≫
        a₁'.fiber.of.obj.curve.marking i := by
    intro i
    rw [← cancel_mono g'.left]
    simp only [Over.comp_left, Category.assoc]
    rw [hl]
    by_cases hi : i = i₁
    · rw [hi]
      rw [show a₁.fiber.of.obj.curve.marking i₁ ≫ g.left ≫ markedMapCurveMap f.hom =
          g.baseLeft.hom.left ≫ g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁ ≫
            g.left ≫ markedMapCurveMap f.hom from by
          rw [← Category.assoc g.baseLeft.hom.left g.baseLeft.inv.left, hIdL, Category.id_comp]]
      rw [hn]
    · have hmark1 : a₁.fiber.of.obj.curve.marking i ≫ g.left =
          g.baseLeft.hom.left ≫ a.fiber.of.obj.curve.marking (e (.inl ⟨i, hi⟩)) :=
        g.left_mark ⟨i, hi⟩
      have hmark1' : a₁'.fiber.of.obj.curve.marking i ≫ g'.left =
          g'.baseLeft.hom.left ≫ a'.fiber.of.obj.curve.marking (e (.inl ⟨i, hi⟩)) :=
        g'.left_mark ⟨i, hi⟩
      rw [← Category.assoc (a₁.fiber.of.obj.curve.marking i) g.left
        (markedMapCurveMap f.hom), hmark1, Category.assoc, hFmark (e (.inl ⟨i, hi⟩))]
      rw [hmark1', ← Category.assoc g'.baseLeft.inv.left g'.baseLeft.hom.left, hIdL',
        Category.id_comp]
  have hfL : l.hom ≫ a₁'.fiber.of.obj.map ≫ pullback.fst sY a₁'.base.hom =
      a₁.fiber.of.obj.map ≫ pullback.fst sY a₁.base.hom := by
    rw [← g'.left_map, ← Category.assoc l.hom g'.left, hl]
    simp only [Category.assoc]
    rw [hFmap, g.left_map]
  -- Right piece: analogous, moving `hn` across the pushout square.
  have hbaseR : r.hom ≫ a₂'.fiber.of.obj.curve.toBase =
      a₂.fiber.of.obj.curve.toBase ≫ (g.baseRight.hom ≫ f.hom.base ≫ g'.baseRight.inv).left := by
    rw [← cancel_mono g'.baseRight.hom.left]
    simp only [Over.comp_left, Category.assoc]
    rw [← g'.right_base, ← Category.assoc r.hom g'.right a'.fiber.of.obj.curve.toBase, hr,
      Category.assoc, hFw.w, ← Category.assoc g.right a.fiber.of.obj.curve.toBase
        f.hom.base.left, g.right_base]
    simp only [Category.assoc]
    rw [show g'.baseRight.inv.left ≫ g'.baseRight.hom.left = 𝟙 _ from
      congrArg (·.left) g'.baseRight.inv_hom_id, Category.comp_id]
  haveI : IsIso (g.baseRight.hom ≫ f.hom.base ≫ g'.baseRight.inv).left := by
    rw [Over.comp_left, Over.comp_left]
    infer_instance
  have hbR : IsPullback r.hom a₂.fiber.of.obj.curve.toBase a₂'.fiber.of.obj.curve.toBase
      (g.baseRight.hom ≫ f.hom.base ≫ g'.baseRight.inv).left :=
    IsPullback.of_horiz_isIso ⟨hbaseR⟩
  have hmR : ∀ i, a₂.fiber.of.obj.curve.marking i ≫ r.hom =
      (g.baseRight.hom ≫ f.hom.base ≫ g'.baseRight.inv).left ≫
        a₂'.fiber.of.obj.curve.marking i := by
    intro i
    rw [← cancel_mono g'.right]
    simp only [Over.comp_left, Category.assoc]
    rw [hr]
    by_cases hi : i = i₂
    · rw [hi]
      rw [← Category.assoc g'.baseRight.inv.left (a₂'.fiber.of.obj.curve.marking i₂) g'.right,
        ← g'.isPushout.w, Category.assoc, ← hn,
        ← Category.assoc (a₁.fiber.of.obj.curve.marking i₁) g.left (markedMapCurveMap f.hom),
        ← Category.assoc g.baseLeft.inv.left (a₁.fiber.of.obj.curve.marking i₁ ≫ g.left)
          (markedMapCurveMap f.hom),
        ← Category.assoc g.baseLeft.inv.left (a₁.fiber.of.obj.curve.marking i₁) g.left,
        g.isPushout.w]
      simp only [Category.assoc]
      rw [← Category.assoc g.baseRight.hom.left g.baseRight.inv.left, hIdR, Category.id_comp]
    · have hmark2 : a₂.fiber.of.obj.curve.marking i ≫ g.right =
          g.baseRight.hom.left ≫ a.fiber.of.obj.curve.marking (e (.inr ⟨i, hi⟩)) :=
        g.right_mark ⟨i, hi⟩
      have hmark2' : a₂'.fiber.of.obj.curve.marking i ≫ g'.right =
          g'.baseRight.hom.left ≫ a'.fiber.of.obj.curve.marking (e (.inr ⟨i, hi⟩)) :=
        g'.right_mark ⟨i, hi⟩
      rw [← Category.assoc (a₂.fiber.of.obj.curve.marking i) g.right
        (markedMapCurveMap f.hom), hmark2, Category.assoc, hFmark (e (.inr ⟨i, hi⟩))]
      rw [hmark2', ← Category.assoc g'.baseRight.inv.left g'.baseRight.hom.left, hIdR',
        Category.id_comp]
  have hfR : r.hom ≫ a₂'.fiber.of.obj.map ≫ pullback.fst sY a₂'.base.hom =
      a₂.fiber.of.obj.map ≫ pullback.fst sY a₂.base.hom := by
    rw [← g'.right_map, ← Category.assoc r.hom g'.right, hr]
    simp only [Category.assoc]
    rw [hFmap, g.right_map]
  obtain ⟨u, hu1, hu2⟩ := markedMapCurveMap_exists
    (g.baseLeft.hom ≫ f.hom.base ≫ g'.baseLeft.inv) l.hom hbL hmL hfL
  obtain ⟨v, hv1, hv2⟩ := markedMapCurveMap_exists
    (g.baseRight.hom ≫ f.hom.base ≫ g'.baseRight.inv) r.hom hbR hmR hfR
  exact ⟨⟨u, hu1, hu2⟩, ⟨v, hv1, hv2⟩⟩

end HodgeAtoms
