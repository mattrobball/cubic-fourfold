module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
public import HodgeAtoms.Nodes.over_tensor_is_pullback
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_reflect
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

/-- On a cartesian associated-bundle chart, rigidity of the original family
along a test arrow implies the same rigidity for its associated family. -/
theorem mixedAssociatedAutomorphismLift {C : Type*} [Category* C]
    (F : C ⥤ P.fullsubcategory.CoGrothendieck) (G : C ⥤ Q.fullsubcategory.CoGrothendieck)
    (π : U.left ⟶ B) (hsq : IsPullback cover (fst U X).left Y.hom π)
    {x y : C} (s : x ⟶ y) {V : Scheme.{0}} (u : V ⟶ U.left)
    (hx : (F.obj y).base.left = V) (hy : (G.obj y).base.left = V)
    (k : ∀ z, (G.obj z).fiber.obj.of.obj.curve.total ≅ (F.obj z).fiber.obj.of.obj.curve.total)
    (nk : markedMapTotalCurveMap Q (G.map s) ≫ (k y).hom =
      (k x).hom ≫ markedMapTotalCurveMap P (F.map s))
    (chart :
      let ξ := (F.obj y).fiber.obj.of.obj
      let ζ := (G.obj y).fiber.obj.of.obj
      (k y).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom (hy.trans hx.symm) ∧
      (∀ a, ζ.curve.marking a ≫ (k y).hom = eqToHom (hy.trans hx.symm) ≫ ξ.curve.marking a) ∧
      ∃ j : ξ.curve.total ⟶ (U ⊗ X).left,
        j ≫ (fst U X).left = ξ.curve.toBase ≫ eqToHom hx ≫ u ∧
        j ≫ (snd U X).left = ξ.map ≫ pullback.fst X.hom (F.obj y).base.hom ∧
        ζ.map ≫ pullback.fst Y.hom (G.obj y).base.hom = (k y).hom ≫ j ≫ cover)
    (rigid : ∀ i : F.obj y ≅ F.obj y, i.hom.base = 𝟙 _ → F.map s ≫ i.hom = F.map s →
      i.hom = 𝟙 _) (l : G.obj y ≅ G.obj y)
    (hl : l.hom.base = 𝟙 _) (hs : G.map s ≫ l.hom = G.map s) : l.hom = 𝟙 _ := by
  obtain ⟨hk, hm, j, ju, jx, jy⟩ := chart
  obtain ⟨i, hi, hc⟩ := associatedCurveIso_reflect U X Y cover P Q u hx hx hy hy rfl rfl
    π hsq l hl (k y) (k y) hk hk hm hm j j ju ju jx jx jy jy
  have h : F.map s ≫ i.hom = F.map s := by
    apply markedMapTotalCurveMap_ext P
    · change ((F.map s).base ≫ i.hom.base).left = _
      rw [hi, eqToHom_refl, Category.comp_id]
    · apply (cancel_epi (k x).hom).mp
      rw [markedMapTotalCurveMap_comp, ← Category.assoc, ← nk, Category.assoc, ← hc,
        ← Category.assoc, ← markedMapTotalCurveMap_comp, hs]
  rw [rigid i hi h, markedMapTotalCurveMap_id, Category.comp_id] at hc
  apply markedMapTotalCurveMap_ext Q
  · rw [hl]; rfl
  · apply (cancel_mono (k y).hom).mp
    rw [hc, markedMapTotalCurveMap_id, Category.id_comp]

end HodgeAtoms
