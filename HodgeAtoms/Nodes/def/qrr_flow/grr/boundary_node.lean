module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_closed
import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersions

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

set_option quotPrecheck false in
local notation "Fam(" p "," m ")" => Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor p m)

variable {S Y : Scheme.{0}} {sY : Y ⟶ S} {n₁ n₂ k : ℕ}
    {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {a₁ a₁' : Fam(sY,n₁)} {a₂ a₂' : Fam(sY,n₂)} {a a' : Fam(sY,k)}

/-- Two gluings of the same two pieces, related by branch isomorphisms over an isomorphism of
the glued families, send the node mark of the first piece to the same point of the glued curve. -/
theorem qrrGluedNode (g : OneNodeGlued i₁ i₂ e a₁ a₂ a) (g' : OneNodeGlued i₁ i₂ e a₁' a₂' a')
    (f : a ≅ a')
    (l : a₁.fiber.of.obj.curve.total ≅ a₁'.fiber.of.obj.curve.total)
    (r : a₂.fiber.of.obj.curve.total ≅ a₂'.fiber.of.obj.curve.total)
    (hl : l.hom ≫ g'.left = g.left ≫ markedMapCurveMap f.hom)
    (hr : r.hom ≫ g'.right = g.right ≫ markedMapCurveMap f.hom) :
    g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁ ≫ g.left ≫ markedMapCurveMap f.hom =
      f.hom.base.left ≫ g'.baseLeft.inv.left ≫ a₁'.fiber.of.obj.curve.marking i₁ ≫ g'.left := by
  have iso {X Z : Over S} (i : X ≅ Z) : i.inv.left ≫ i.hom.left = 𝟙 _ :=
    congrArg (·.left) i.inv_hom_id
  have sec {X Z : Over S} (i : X ≅ Z) {n : ℕ} (C : PointedPrestableFamily X.left n) (l : Fin n) :
      (i.inv.left ≫ C.marking l) ≫ C.toBase ≫ i.hom.left = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc (C.marking l), C.marking_comp_toBase, Category.id_comp,
      iso]
  have hpb : IsPullback (g'.baseLeft.inv.left ≫ a₁'.fiber.of.obj.curve.marking i₁)
      (g'.baseRight.inv.left ≫ a₂'.fiber.of.obj.curve.marking i₂) g'.left g'.right := by
    have : IsClosedImmersion (g'.baseLeft.inv.left ≫ a₁'.fiber.of.obj.curve.marking i₁) :=
      g'.closed.1.1
    have : IsClosedImmersion (g'.baseRight.inv.left ≫ a₂'.fiber.of.obj.curve.marking i₂) :=
      g'.closed.1.2
    have : HasPushout (g'.baseLeft.inv.left ≫ a₁'.fiber.of.obj.curve.marking i₁)
        (g'.baseRight.inv.left ≫ a₂'.fiber.of.obj.curve.marking i₂) :=
      g'.isPushout.hasPushout
    refine (Stacks.AlgebraicGeometry.isPullback_pushout_of_isClosedImmersion
      (g'.baseLeft.inv.left ≫ a₁'.fiber.of.obj.curve.marking i₁)
      (g'.baseRight.inv.left ≫ a₂'.fiber.of.obj.curve.marking i₂)).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) g'.isPushout.isoPushout.symm ?_ ?_ ?_ ?_ <;> simp
  have hcommon : ((g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁) ≫ l.hom) ≫ g'.left =
      ((g.baseRight.inv.left ≫ a₂.fiber.of.obj.curve.marking i₂) ≫ r.hom) ≫ g'.right := by
    calc ((g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁) ≫ l.hom) ≫ g'.left
        = (g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁) ≫ l.hom ≫ g'.left :=
          Category.assoc _ _ _
      _ = (g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁) ≫ g.left ≫
            markedMapCurveMap f.hom :=
          congrArg ((g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁) ≫ ·) hl
      _ = ((g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁) ≫ g.left) ≫
            markedMapCurveMap f.hom := (Category.assoc _ _ _).symm
      _ = ((g.baseRight.inv.left ≫ a₂.fiber.of.obj.curve.marking i₂) ≫ g.right) ≫
            markedMapCurveMap f.hom :=
          congrArg (· ≫ markedMapCurveMap f.hom) g.isPushout.w
      _ = (g.baseRight.inv.left ≫ a₂.fiber.of.obj.curve.marking i₂) ≫ g.right ≫
            markedMapCurveMap f.hom := Category.assoc _ _ _
      _ = (g.baseRight.inv.left ≫ a₂.fiber.of.obj.curve.marking i₂) ≫ r.hom ≫ g'.right :=
          congrArg ((g.baseRight.inv.left ≫ a₂.fiber.of.obj.curve.marking i₂) ≫ ·) hr.symm
      _ = ((g.baseRight.inv.left ≫ a₂.fiber.of.obj.curve.marking i₂) ≫ r.hom) ≫ g'.right :=
          (Category.assoc _ _ _).symm
  obtain ⟨u, hu1, _hu2⟩ := hpb.exists_lift _ _ hcommon
  have hsec' : (g'.baseLeft.inv.left ≫ a₁'.fiber.of.obj.curve.marking i₁) ≫ g'.left ≫
      a'.fiber.of.obj.curve.toBase = 𝟙 a'.base.left := by
    calc (g'.baseLeft.inv.left ≫ a₁'.fiber.of.obj.curve.marking i₁) ≫ g'.left ≫
          a'.fiber.of.obj.curve.toBase
        = (g'.baseLeft.inv.left ≫ a₁'.fiber.of.obj.curve.marking i₁) ≫
            a₁'.fiber.of.obj.curve.toBase ≫ g'.baseLeft.hom.left :=
          congrArg ((g'.baseLeft.inv.left ≫ a₁'.fiber.of.obj.curve.marking i₁) ≫ ·) g'.left_base
      _ = 𝟙 a'.base.left := sec g'.baseLeft a₁'.fiber.of.obj.curve i₁
  have hsec : (g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁) ≫ g.left ≫
      a.fiber.of.obj.curve.toBase = 𝟙 a.base.left := by
    calc (g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁) ≫ g.left ≫
          a.fiber.of.obj.curve.toBase
        = (g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁) ≫
            a₁.fiber.of.obj.curve.toBase ≫ g.baseLeft.hom.left :=
          congrArg ((g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁) ≫ ·) g.left_base
      _ = 𝟙 a.base.left := sec g.baseLeft a₁.fiber.of.obj.curve i₁
  have hcart : markedMapCurveMap f.hom ≫ a'.fiber.of.obj.curve.toBase =
      a.fiber.of.obj.curve.toBase ≫ f.hom.base.left :=
    (markedMapCurveMap_cartesian f.hom).1.w
  have hu_eq : u = f.hom.base.left := by
    calc u = u ≫ (g'.baseLeft.inv.left ≫ a₁'.fiber.of.obj.curve.marking i₁) ≫ g'.left ≫
          a'.fiber.of.obj.curve.toBase := by
          rw [hsec', Category.comp_id]
      _ = (g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁) ≫ l.hom ≫ g'.left ≫
          a'.fiber.of.obj.curve.toBase := by
          rw [← Category.assoc u (g'.baseLeft.inv.left ≫ a₁'.fiber.of.obj.curve.marking i₁)
            (g'.left ≫ a'.fiber.of.obj.curve.toBase), hu1,
            Category.assoc (g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁) l.hom
            (g'.left ≫ a'.fiber.of.obj.curve.toBase)]
      _ = (g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁) ≫ g.left ≫
          markedMapCurveMap f.hom ≫ a'.fiber.of.obj.curve.toBase := by
          rw [← Category.assoc l.hom g'.left a'.fiber.of.obj.curve.toBase, hl,
            Category.assoc g.left (markedMapCurveMap f.hom) a'.fiber.of.obj.curve.toBase]
      _ = (g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁) ≫ g.left ≫
          a.fiber.of.obj.curve.toBase ≫ f.hom.base.left := by rw [hcart]
      _ = f.hom.base.left := by
          rw [← Category.assoc g.left a.fiber.of.obj.curve.toBase f.hom.base.left,
            ← Category.assoc (g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁)
              (g.left ≫ a.fiber.of.obj.curve.toBase) f.hom.base.left, hsec, Category.id_comp]
  calc g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁ ≫ g.left ≫ markedMapCurveMap f.hom
      = (g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁) ≫ g.left ≫
          markedMapCurveMap f.hom := by simp only [Category.assoc]
    _ = (g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁) ≫ l.hom ≫ g'.left := by
        rw [hl]
    _ = (u ≫ (g'.baseLeft.inv.left ≫ a₁'.fiber.of.obj.curve.marking i₁)) ≫ g'.left := by
        rw [hu1, Category.assoc (g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁) l.hom
          g'.left]
    _ = f.hom.base.left ≫ (g'.baseLeft.inv.left ≫ a₁'.fiber.of.obj.curve.marking i₁) ≫
          g'.left := by
        rw [hu_eq, Category.assoc f.hom.base.left
          (g'.baseLeft.inv.left ≫ a₁'.fiber.of.obj.curve.marking i₁) g'.left]
    _ = f.hom.base.left ≫ g'.baseLeft.inv.left ≫ a₁'.fiber.of.obj.curve.marking i₁ ≫
          g'.left := by simp only [Category.assoc]

end HodgeAtoms
