module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_closed
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_base_change.pushout_of_sections

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
universe u
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "Fam(" p "," m ")" => Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor p m)

/-- Arrows of the two pieces over the same arrow of bases glue to exactly one arrow of the glued
families. -/
theorem OneNodeGlued.arrow {S Y : Scheme.{u}} {sY : Y ⟶ S} {n₁ n₂ k : ℕ}
    {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {a₁ a₁' : Fam(sY,n₁)} {a₂ a₂' : Fam(sY,n₂)} {a a' : Fam(sY,k)}
    (g' : OneNodeGlued i₁ i₂ e a₁' a₂' a') (g : OneNodeGlued i₁ i₂ e a₁ a₂ a)
    (f₁ : a₁' ⟶ a₁) (f₂ : a₂' ⟶ a₂) (t : a'.base ⟶ a.base)
    (h₁ : g'.baseLeft.hom ≫ t = f₁.base ≫ g.baseLeft.hom)
    (h₂ : g'.baseRight.hom ≫ t = f₂.base ≫ g.baseRight.hom) :
    ∃! f : a' ⟶ a, f.base = t ∧
      g'.left ≫ markedMapCurveMap f = markedMapCurveMap f₁ ≫ g.left ∧
      g'.right ≫ markedMapCurveMap f = markedMapCurveMap f₂ ≫ g.right := by
  have h₁' : g'.baseLeft.hom.left ≫ t.left = f₁.base.left ≫ g.baseLeft.hom.left :=
    congrArg (·.left) h₁
  have h₂' : g'.baseRight.hom.left ≫ t.left = f₂.base.left ≫ g.baseRight.hom.left :=
    congrArg (·.left) h₂
  have j₁ : g'.baseLeft.inv.left ≫ f₁.base.left = t.left ≫ g.baseLeft.inv.left :=
    congrArg (·.left) (show g'.baseLeft.inv ≫ f₁.base = t ≫ g.baseLeft.inv by
      rw [Iso.inv_comp_eq, ← Category.assoc, h₁, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  have j₂ : g'.baseRight.inv.left ≫ f₂.base.left = t.left ≫ g.baseRight.inv.left :=
    congrArg (·.left) (show g'.baseRight.inv ≫ f₂.base = t ≫ g.baseRight.inv by
      rw [Iso.inv_comp_eq, ← Category.assoc, h₂, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  have iso {X Z : Over S} (i : X ≅ Z) : i.inv.left ≫ i.hom.left = 𝟙 _ :=
    congrArg (·.left) i.inv_hom_id
  have isIso {X Z : Over S} (i : X ≅ Z) : IsIso i.hom.left := ((Over.forget S).mapIso i).isIso_hom
  obtain ⟨c₁, m₁, r₁⟩ := markedMapCurveMap_cartesian f₁
  obtain ⟨c₂, m₂, r₂⟩ := markedMapCurveMap_cartesian f₂
  obtain ⟨⟨_, _⟩, _, _⟩ := g.closed
  let p₁ := markedMapCurveMap f₁
  let p₂ := markedMapCurveMap f₂
  let A := a.fiber.of.obj
  let A' := a'.fiber.of.obj
  let x₁ := a₁.fiber.of.obj.curve
  let x₂ := a₂.fiber.of.obj.curve
  let x₁' := a₁'.fiber.of.obj.curve
  let x₂' := a₂'.fiber.of.obj.curve
  have := isIso g.baseLeft
  have := isIso g'.baseLeft
  have := isIso g.baseRight
  have := isIso g'.baseRight
  have d₁ : IsPullback p₁ (x₁'.toBase ≫ g'.baseLeft.hom.left) (x₁.toBase ≫ g.baseLeft.hom.left)
      t.left := c₁.paste_vert (IsPullback.of_vert_isIso ⟨h₁'.symm⟩)
  have d₂ : IsPullback p₂ (x₂'.toBase ≫ g'.baseRight.hom.left) (x₂.toBase ≫ g.baseRight.hom.left)
      t.left := c₂.paste_vert (IsPullback.of_vert_isIso ⟨h₂'.symm⟩)
  let P := pullback A.curve.toBase t.left
  let u : x₁'.total ⟶ P := pullback.lift (p₁ ≫ g.left) (x₁'.toBase ≫ g'.baseLeft.hom.left)
    (by rw [Category.assoc, g.left_base]; exact d₁.w)
  let v : x₂'.total ⟶ P := pullback.lift (p₂ ≫ g.right) (x₂'.toBase ≫ g'.baseRight.hom.left)
    (by rw [Category.assoc, g.right_base]; exact d₂.w)
  have u1 : u ≫ pullback.fst _ _ = p₁ ≫ g.left := pullback.lift_fst _ _ _
  have u2 : u ≫ pullback.snd _ _ = x₁'.toBase ≫ g'.baseLeft.hom.left := pullback.lift_snd _ _ _
  have v1 : v ≫ pullback.fst _ _ = p₂ ≫ g.right := pullback.lift_fst _ _ _
  have v2 : v ≫ pullback.snd _ _ = x₂'.toBase ≫ g'.baseRight.hom.left := pullback.lift_snd _ _ _
  have sec {X Z : Over S} (i : X ≅ Z) {n : ℕ} (C : PointedPrestableFamily X.left n) (l : Fin n) :
      (i.inv.left ≫ C.marking l) ≫ C.toBase ≫ i.hom.left = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc (C.marking l), C.marking_comp_toBase, Category.id_comp, iso]
  have po : IsPushout (g'.baseLeft.inv.left ≫ x₁'.marking i₁)
      (g'.baseRight.inv.left ≫ x₂'.marking i₂) u v := by
    refine isPushout_sections_baseChange g.isPushout A.curve.toBase t.left
      ?_ (xf := p₁) (xs := x₁'.toBase ≫ g'.baseLeft.hom.left) ?_
      (yf := p₂) (ys := x₂'.toBase ≫ g'.baseRight.hom.left) ?_
      (IsPullback.of_hasPullback _ _) ?_ (sec g'.baseLeft x₁' i₁) ?_ (sec g'.baseRight x₂' i₂)
      u1 u2 v1 v2
    · rw [g.left_base]; exact sec g.baseLeft x₁ i₁
    · rw [g.left_base]; exact d₁
    · rw [g.right_base]; exact d₂
    · rw [Category.assoc, ← Category.assoc t.left, ← j₁, Category.assoc]
      exact congrArg (_ ≫ ·) (m₁ i₁)
    · rw [Category.assoc, ← Category.assoc t.left, ← j₂, Category.assoc]
      exact congrArg (_ ≫ ·) (m₂ i₂)
  let E : A'.curve.total ≅ P := g'.isPushout.isoIsPushout _ _ po
  have e1 : g'.left ≫ E.hom = u := g'.isPushout.inl_isoIsPushout_hom _ _ po
  have e2 : g'.right ≫ E.hom = v := g'.isPushout.inr_isoIsPushout_hom _ _ po
  let c : A'.curve.total ⟶ A.curve.total := E.hom ≫ pullback.fst _ _
  have k1 : g'.left ≫ c = p₁ ≫ g.left := by rw [← Category.assoc, e1, u1]
  have k2 : g'.right ≫ c = p₂ ≫ g.right := by rw [← Category.assoc, e2, v1]
  have kb : E.hom ≫ pullback.snd _ _ = A'.curve.toBase := by
    apply g'.isPushout.hom_ext
    · rw [← Category.assoc, e1, u2]; exact g'.left_base.symm
    · rw [← Category.assoc, e2, v2]; exact g'.right_base.symm
  have km (i) : A'.curve.marking i ≫ c = t.left ≫ A.curve.marking i := by
    obtain ⟨x, rfl⟩ := e.surjective i
    rcases x with x | x
    · rw [← cancel_epi g'.baseLeft.hom.left, ← Category.assoc, ← g'.left_mark, Category.assoc, k1,
        ← Category.assoc, ← Category.assoc, h₁']
      exact (congrArg (· ≫ g.left) (m₁ x.1)).trans ((Category.assoc _ _ _).trans
        ((congrArg (f₁.base.left ≫ ·) (g.left_mark x)).trans (Category.assoc _ _ _).symm))
    · rw [← cancel_epi g'.baseRight.hom.left, ← Category.assoc, ← g'.right_mark, Category.assoc, k2,
        ← Category.assoc, ← Category.assoc, h₂']
      exact (congrArg (· ≫ g.right) (m₂ x.1)).trans ((Category.assoc _ _ _).trans
        ((congrArg (f₂.base.left ≫ ·) (g.right_mark x)).trans (Category.assoc _ _ _).symm))
  have kf : c ≫ A.map ≫ pullback.fst sY a.base.hom = A'.map ≫ pullback.fst sY a'.base.hom := by
    apply g'.isPushout.hom_ext
    · rw [← Category.assoc, k1, Category.assoc, g.left_map, g'.left_map]
      exact r₁
    · rw [← Category.assoc, k2, Category.assoc, g.right_map, g'.right_map]
      exact r₂
  have sq : IsPullback c A'.curve.toBase A.curve.toBase t.left :=
    IsPullback.of_iso_pullback ⟨by
      rw [Category.assoc, pullback.condition, ← Category.assoc, kb]⟩ E rfl kb
  obtain ⟨f, fb, ft⟩ := markedMapCurveMap_exists t c sq km kf
  refine ⟨f, ⟨fb, by rw [ft]; exact k1, by rw [ft]; exact k2⟩, fun f' hf' => ?_⟩
  refine markedMapCurveMap_ext (hf'.1.trans fb.symm) ?_
  apply g'.isPushout.hom_ext
  · rw [hf'.2.1, ft]; exact k1.symm
  · rw [hf'.2.2, ft]; exact k2.symm

end HodgeAtoms
