module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_reflect
import StacksFrontier.AlgebraicGeometry.Stacks.ChowLemma.ChangeOfBaseSpaceStack
public import HodgeAtoms.Nodes.over_tensor_is_pullback
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry HodgeAtoms.Stack MonoidalCategory
open SemiCartesianMonoidalCategory

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {S B : Scheme.{0}} (U X : Over S) (Y : Over B)
    (cover : (U ⊗ X).left ⟶ Y.left) {n : ℕ}
    (P : (markedMapSlicePseudofunctor X.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
    (Q : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [Q.IsClosedUnderMapObj]

/-- At a fixed principal coordinate the natural marked-curve comparison
transfers unique lifting from the original to the associated target. -/
theorem associatedCurveArrowLift {V : Scheme.{0}} (u : V ⟶ U.left)
    {x x' : P.fullsubcategory.CoGrothendieck} {y y' : Q.fullsubcategory.CoGrothendieck}
    (hx : x.base.left = V) (hx' : x'.base.left = V)
    (hy : y.base.left = V) (hy' : y'.base.left = V)
    (π : U.left ⟶ B)
    (hsq : IsPullback cover (fst U X).left Y.hom π)
    (l : y ≅ y') (hl : l.hom.base.left ≫ eqToHom hy' = eqToHom hy)
    (k : y.fiber.obj.of.obj.curve.total ≅ x.fiber.obj.of.obj.curve.total)
    (k' : y'.fiber.obj.of.obj.curve.total ≅ x'.fiber.obj.of.obj.curve.total)
    (hk : k.hom ≫ x.fiber.obj.of.obj.curve.toBase =
      y.fiber.obj.of.obj.curve.toBase ≫ eqToHom (hy.trans hx.symm))
    (hk' : k'.hom ≫ x'.fiber.obj.of.obj.curve.toBase =
      y'.fiber.obj.of.obj.curve.toBase ≫ eqToHom (hy'.trans hx'.symm))
    (hm : ∀ a, y.fiber.obj.of.obj.curve.marking a ≫ k.hom =
      eqToHom (hy.trans hx.symm) ≫ x.fiber.obj.of.obj.curve.marking a)
    (hm' : ∀ a, y'.fiber.obj.of.obj.curve.marking a ≫ k'.hom =
      eqToHom (hy'.trans hx'.symm) ≫ x'.fiber.obj.of.obj.curve.marking a)
    (j : x.fiber.obj.of.obj.curve.total ⟶ (U ⊗ X).left)
    (j' : x'.fiber.obj.of.obj.curve.total ⟶ (U ⊗ X).left)
    (ju : j ≫ (fst U X).left = x.fiber.obj.of.obj.curve.toBase ≫ eqToHom hx ≫ u)
    (ju' : j' ≫ (fst U X).left = x'.fiber.obj.of.obj.curve.toBase ≫ eqToHom hx' ≫ u)
    (jx : j ≫ (snd U X).left = x.fiber.obj.of.obj.map ≫ pullback.fst X.hom x.base.hom)
    (jx' : j' ≫ (snd U X).left = x'.fiber.obj.of.obj.map ≫ pullback.fst X.hom x'.base.hom)
    (jy : y.fiber.obj.of.obj.map ≫ pullback.fst Y.hom y.base.hom = k.hom ≫ j ≫ cover)
    (jy' : y'.fiber.obj.of.obj.map ≫ pullback.fst Y.hom y'.base.hom = k'.hom ≫ j' ≫ cover)
    {I : Type*} (f : I → (x ⟶ x')) (g : I → (y ⟶ y'))
    (bf : ∀ a, (f a).base.left ≫ eqToHom hx' = eqToHom hx)
    (bg : ∀ a, (g a).base.left ≫ eqToHom hy' = eqToHom hy)
    (hn : ∀ a, markedMapTotalCurveMap Q (g a) ≫ k'.hom =
      k.hom ≫ markedMapTotalCurveMap P (f a))
    (hf : ∀ m : x ⟶ x', m.base.left ≫ eqToHom hx' = eqToHom hx → ∃! a, f a = m) :
    ∃! a, g a = l.hom := by
  have proj (z : P.fullsubcategory.CoGrothendieck) (hz : z.base.left = V)
      (t : z.fiber.obj.of.obj.curve.total ⟶ (U ⊗ X).left)
      (ht : t ≫ (fst U X).left = z.fiber.obj.of.obj.curve.toBase ≫ eqToHom hz ≫ u)
      (ht' : t ≫ (snd U X).left = z.fiber.obj.of.obj.map ≫ pullback.fst X.hom z.base.hom) :
      z.base.hom = eqToHom hz ≫ u ≫ U.hom := by
    haveI := Flat.epi_of_flat_of_surjective z.fiber.obj.of.obj.curve.toBase
    apply (cancel_epi z.fiber.obj.of.obj.curve.toBase).mp
    have he := congrArg (fun b => t ≫ b) ((Over.w (snd U X)).trans (Over.w (fst U X)).symm)
    dsimp only at he
    rw [← Category.assoc, ht', Category.assoc, pullback.condition,
      ← Category.assoc z.fiber.obj.of.obj.map, z.fiber.obj.of.obj.w,
      ← Category.assoc t, ht] at he
    simpa only [Category.assoc] using he
  have hw : eqToHom (hx.trans hx'.symm) ≫ x'.base.hom = x.base.hom := by
    rw [proj x hx j ju jx, proj x' hx' j' ju' jx', eqToHom_trans_assoc]
  have hbase := Stacks.CategoryTheory.Over.eq_of_left_eq_eqToHom
    (Over.homMk _ hw : x.base ⟶ x'.base) (hx.trans hx'.symm) rfl
  have he : l.hom.base.left = eqToHom (hy.trans hy'.symm) := by
    rw [← cancel_mono (eqToHom hy'), hl, eqToHom_trans]
  have h := Stacks.CategoryTheory.Over.eq_of_left_eq_eqToHom l.hom.base _ he
  have hl' : l.hom.base = eqToHom h := Over.OverMorphism.ext (by rw [Over.eqToHom_left]; exact he)
  obtain ⟨m,bm,hm⟩ := associatedCurveIso_reflect U X Y cover P Q u hx hx' hy hy' h hbase
    π hsq l hl' k k' hk hk' hm hm' j j' ju ju' jx jx' jy jy'
  obtain ⟨a,ha,ha'⟩ := hf m.hom (by rw [bm, Over.eqToHom_left, eqToHom_trans])
  refine ⟨a,markedMapTotalCurveMap_ext Q _ _ ?_ ?_,?_⟩
  · exact (cancel_mono (eqToHom hy')).mp ((bg a).trans hl.symm)
  · apply (cancel_mono k'.hom).mp
    rw [hn, ha, hm]
  intro b hb
  change g b = l.hom at hb
  apply ha'
  apply markedMapTotalCurveMap_ext P
  · apply (cancel_mono (eqToHom hx')).mp
    rw [bf, bm, Over.eqToHom_left, eqToHom_trans]
  · apply (cancel_epi k.hom).mp
    rw [← hn, hb, hm]

end HodgeAtoms
