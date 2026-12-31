module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
universe u
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "Fam(" p "," m ")" => Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor p m)

/-- An arrow of families over an isomorphism of bases is an isomorphism. -/
theorem markedMapFamily_iso {S Y : Scheme.{u}} {sY : Y ⟶ S} {n : ℕ} {a b : Fam(sY,n)} (f : a ⟶ b)
    (t : b.base ⟶ a.base) (h₁ : f.base ≫ t = 𝟙 _) (h₂ : t ≫ f.base = 𝟙 _) :
    ∃ u : a ≅ b, u.hom = f ∧ u.inv.base = t := by
  let i : a.base ≅ b.base := ⟨f.base, t, h₁, h₂⟩
  have : IsIso f.base.left := ((Over.forget S).mapIso i).isIso_hom
  have : IsIso t.left := ((Over.forget S).mapIso i).isIso_inv
  obtain ⟨sq, hm, hf⟩ := markedMapCurveMap_cartesian f
  have : IsIso (markedMapCurveMap f) := sq.isIso_fst_of_isIso
  have k1 : f.base.left ≫ t.left = 𝟙 _ := congrArg (·.left) h₁
  have k2 : t.left ≫ f.base.left = 𝟙 _ := congrArg (·.left) h₂
  obtain ⟨g, gb, gc⟩ := markedMapCurveMap_exists t (inv (markedMapCurveMap f))
    (IsPullback.of_horiz_isIso ⟨by
      rw [IsIso.inv_comp_eq, ← Category.assoc, sq.w, Category.assoc, k1, Category.comp_id]⟩)
    (fun j => by
      rw [IsIso.comp_inv_eq, Category.assoc, hm, ← Category.assoc, k2, Category.id_comp])
    (by rw [IsIso.inv_comp_eq, hf])
  refine ⟨⟨f, g, markedMapCurveMap_ext ?_ ?_, markedMapCurveMap_ext ?_ ?_⟩, rfl, gb⟩
  · exact (congrArg (f.base ≫ ·) gb).trans h₁
  · rw [markedMapCurveMap_comp, gc, IsIso.hom_inv_id, markedMapCurveMap_id]
  · exact (congrArg (· ≫ f.base) gb).trans h₂
  · rw [markedMapCurveMap_comp, gc, IsIso.inv_hom_id, markedMapCurveMap_id]

/-- Gluing data can be carried along isomorphisms of the two pieces and of the glued family. -/
theorem OneNodeGlued.transport {S Y : Scheme.{u}} {sY : Y ⟶ S} {n₁ n₂ k : ℕ}
    {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {a₁ a₁' : Fam(sY,n₁)} {a₂ a₂' : Fam(sY,n₂)} {a a' : Fam(sY,k)}
    (g : OneNodeGlued i₁ i₂ e a₁ a₂ a) (u₁ : a₁' ≅ a₁) (u₂ : a₂' ≅ a₂) (u : a ≅ a') :
    ∃ g' : OneNodeGlued i₁ i₂ e a₁' a₂' a',
      (g'.baseLeft.hom = u₁.hom.base ≫ g.baseLeft.hom ≫ u.hom.base ∧
        g'.baseRight.hom = u₂.hom.base ≫ g.baseRight.hom ≫ u.hom.base) ∧
      g'.left = markedMapCurveMap u₁.hom ≫ g.left ≫ markedMapCurveMap u.hom ∧
      g'.right = markedMapCurveMap u₂.hom ≫ g.right ≫ markedMapCurveMap u.hom := by
  let F (m : ℕ) := Pseudofunctor.CoGrothendieck.forget (markedMapSlicePseudofunctor sY m)
  let c {m : ℕ} {x y : Fam(sY,m)} (v : x ≅ y) :
      x.fiber.of.obj.curve.total ≅ y.fiber.of.obj.curve.total :=
    ⟨markedMapCurveMap v.hom, markedMapCurveMap v.inv,
      by rw [← markedMapCurveMap_comp, v.hom_inv_id, markedMapCurveMap_id],
      by rw [← markedMapCurveMap_comp, v.inv_hom_id, markedMapCurveMap_id]⟩
  have sec {m : ℕ} {x y : Fam(sY,m)} (v : x ≅ y) (b : y.base ≅ a.base) (j : Fin m) :
      (b.inv.left ≫ y.fiber.of.obj.curve.marking j) ≫ markedMapCurveMap v.inv =
        u.hom.base.left ≫ (((F m).mapIso v ≪≫ b ≪≫ (F k).mapIso u).inv.left ≫
          x.fiber.of.obj.curve.marking j) := by
    have h : u.hom.base.left ≫ ((F m).mapIso v ≪≫ b ≪≫ (F k).mapIso u).inv.left =
        b.inv.left ≫ v.inv.base.left := by
      have h' : u.hom.base ≫ ((F m).mapIso v ≪≫ b ≪≫ (F k).mapIso u).inv =
          b.inv ≫ v.inv.base := by
        have hu : u.hom.base ≫ u.inv.base = 𝟙 _ := congrArg (·.base) u.hom_inv_id
        change u.hom.base ≫ (u.inv.base ≫ b.inv) ≫ v.inv.base = _
        rw [← Category.assoc, ← Category.assoc, hu, Category.id_comp]
      exact congrArg (·.left) h'
    rw [Category.assoc, (markedMapCurveMap_cartesian v.inv).2.1 j, ← Category.assoc, ← h,
      Category.assoc]
  have cc {m : ℕ} {x y : Fam(sY,m)} (v : x ≅ y) {Z : Scheme.{u}}
      (w : y.fiber.of.obj.curve.total ⟶ Z) :
      markedMapCurveMap v.inv ≫ markedMapCurveMap v.hom ≫ w = w := (c v).inv_hom_id_assoc w
  obtain ⟨⟨w⟩, wm, wf⟩ := markedMapCurveMap_cartesian u.hom
  obtain ⟨⟨w₁⟩, wm₁, wf₁⟩ := markedMapCurveMap_cartesian u₁.hom
  obtain ⟨⟨w₂⟩, wm₂, wf₂⟩ := markedMapCurveMap_cartesian u₂.hom
  exact ⟨{
    baseLeft := (F n₁).mapIso u₁ ≪≫ g.baseLeft ≪≫ (F k).mapIso u
    baseRight := (F n₂).mapIso u₂ ≪≫ g.baseRight ≪≫ (F k).mapIso u
    left := markedMapCurveMap u₁.hom ≫ g.left ≫ markedMapCurveMap u.hom
    right := markedMapCurveMap u₂.hom ≫ g.right ≫ markedMapCurveMap u.hom
    isPushout := IsPushout.of_iso g.isPushout ((Over.forget S).mapIso ((F k).mapIso u))
      (c u₁).symm (c u₂).symm (c u) (sec u₁ g.baseLeft i₁) (sec u₂ g.baseRight i₂)
      (cc u₁ _).symm (cc u₂ _).symm
    left_base := by
      change _ = _ ≫ u₁.hom.base.left ≫ g.baseLeft.hom.left ≫ u.hom.base.left
      rw [Category.assoc, Category.assoc, w.w, ← Category.assoc g.left, g.left_base,
        Category.assoc, ← Category.assoc, w₁.w, Category.assoc]
    right_base := by
      change _ = _ ≫ u₂.hom.base.left ≫ g.baseRight.hom.left ≫ u.hom.base.left
      rw [Category.assoc, Category.assoc, w.w, ← Category.assoc g.right, g.right_base,
        Category.assoc, ← Category.assoc, w₂.w, Category.assoc]
    left_map := by rw [Category.assoc, Category.assoc, wf, g.left_map, wf₁]
    right_map := by rw [Category.assoc, Category.assoc, wf, g.right_map, wf₂]
    left_mark := fun t => by
      change _ = (u₁.hom.base.left ≫ g.baseLeft.hom.left ≫ u.hom.base.left) ≫ _
      rw [← Category.assoc, wm₁, Category.assoc, ← Category.assoc (a₁.fiber.of.obj.curve.marking t.1),
        g.left_mark, Category.assoc, wm, Category.assoc, Category.assoc]
    right_mark := fun t => by
      change _ = (u₂.hom.base.left ≫ g.baseRight.hom.left ≫ u.hom.base.left) ≫ _
      rw [← Category.assoc, wm₂, Category.assoc, ← Category.assoc (a₂.fiber.of.obj.curve.marking t.1),
        g.right_mark, Category.assoc, wm, Category.assoc, Category.assoc] },
    ⟨rfl, rfl⟩, rfl, rfl⟩

end HodgeAtoms
