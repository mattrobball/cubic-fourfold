module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_stable_comparison
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.curve_inclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.slice_cell.api

public section
open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open Pseudofunctor.CoGrothendieck (map mapCompIso)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local instance] stableMapObjectProperty_isClosed

/-- Inverting the composite of two identifications of marked families
preserves projections, markings and the map to the target. -/
theorem verticalCurveComposite {Z W X U V T Y : Scheme.{0}} {I : Type}
    (a : Z ≅ W) (e : W ≅ X) (f : U ⟶ V) (g : V ⟶ T) (h : T = U)
    (p : Z ⟶ U) (q : W ⟶ V) (r : X ⟶ T)
    (l : I → (U ⟶ Z)) (m : I → (V ⟶ W)) (n : I → (T ⟶ X))
    (u : Z ⟶ Y) (v : W ⟶ Y) (w : X ⟶ Y)
    (hd : f ≫ g = eqToHom h.symm)
    (ha : a.hom ≫ q = p ≫ f) (hb : ∀ j, l j ≫ a.hom = f ≫ m j) (hc : a.hom ≫ v = u)
    (he : e.hom ≫ r = q ≫ g) (hi : ∀ j, m j ≫ e.hom = g ≫ n j) (hj : v = e.hom ≫ w) :
    (a ≪≫ e).inv ≫ p = r ≫ eqToHom h ∧
    (∀ j, n j ≫ (a ≪≫ e).inv = eqToHom h ≫ l j) ∧ (a ≪≫ e).inv ≫ u = w := by
  subst h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hd ⊢
  refine ⟨?_, fun j => ?_, ?_⟩
  · rw [Iso.inv_comp_eq, Iso.trans_hom, Category.assoc, he, ← Category.assoc, ha,
      Category.assoc, hd, Category.comp_id]
  · rw [Iso.comp_inv_eq, Iso.trans_hom, ← Category.assoc, hb, Category.assoc, hi,
      ← Category.assoc, hd, Category.id_comp]
  · rw [Iso.inv_comp_eq, Iso.trans_hom, Category.assoc, ← hj, hc]

theorem verticalInverseNatural {A B C D E F : Scheme.{0}}
    (a : A ≅ B) (b : D ≅ E) (e : B ≅ C) (r : E ≅ F)
    (f : A ⟶ D) (g : B ⟶ E) (k : C ⟶ F)
    (h : f ≫ b.hom = a.hom ≫ g) (i : g ≫ r.hom = e.hom ≫ k) :
    k ≫ (b ≪≫ r).inv = (a ≪≫ e).inv ≫ f := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, Iso.trans_hom, Iso.trans_hom, ← Category.assoc f,
    h, Category.assoc, Category.assoc, i]

theorem verticalCompositeSliceCell {S : Scheme.{0}}
    {F G H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {C R : SchPseudofunctor.{0}} (k : C ⟶ sliceExtension F) (Φ : C ⟶ R)
    (α : R ⟶ sliceExtension G) (d : F ⟶ H) (q : G ⟶ H)
    (h : k ≫ sliceExtensionMap d ≅ (Φ ≫ α) ≫ sliceExtensionMap q) :
    let Z := map k ⋙ sliceExtensionTotalComparison F
    let W := map Φ ⋙ map α ⋙ sliceExtensionTotalComparison G
    ∃ i : Z ⋙ map d ≅ W ⋙ map q, ∀ x,
      (i.hom.app x).base.left =
        eqToHom (((map k).obj x).fiber.2.trans ((map α).obj ((map Φ).obj x)).fiber.2.symm) := by
    intro Z W
    have hs : ∃ (i : Z ⋙ map d ≅
        (map (Φ ≫ α) ⋙ sliceExtensionTotalComparison G) ⋙ map q)
        (d : ∀ x, (Z.obj x).base.left = ((map (Φ ≫ α) ⋙
          sliceExtensionTotalComparison G).obj x).base.left),
        ∀ x, (i.hom.app x).base.left = eqToHom (d x) := by
      obtain ⟨j, hj⟩ := verticalSliceCell k (Φ ≫ α) d q h
      exact ⟨j, fun x => ((map k).obj x).fiber.2.trans ((map (Φ ≫ α)).obj x).fiber.2.symm, hj⟩
    rw [Pseudofunctor.CoGrothendieck.map_comp_eq Φ α] at hs
    obtain ⟨j, _, hj⟩ := hs
    exact ⟨j, hj⟩

/-- The comparison with the absolute stable map identifies the source curves
over the test schemes, preserving the markings and evaluation into the target. -/
theorem verticalFamilyCurveAlong {S B Y : Scheme.{0}} (p : Y ⟶ B) (b : B ⟶ S) (n : ℕ)
    (P : (markedMapSlicePseudofunctor p n).ObjectProperty) [P.IsClosedUnderMapObj]
    (Q D : (markedMapSlicePseudofunctor (p ≫ b) n).ObjectProperty)
    [Q.IsClosedUnderMapObj] [D.IsClosedUnderMapObj]
    {C R : Type 1} [Category.{0} C] [Category.{0} R] (u : C ⥤ R)
    (X : R ⥤ P.fullsubcategory.CoGrothendieck) (Z : R ⥤ Q.fullsubcategory.CoGrothendieck)
    (T : C ⥤ D.fullsubcategory.CoGrothendieck)
    (r : ∀ x, (Z.obj x).base.left ⟶ (X.obj x).base.left) :
    ∀ (e : ∀ x, (Z.obj x).fiber.obj.of.obj.curve.total ≅ (X.obj x).fiber.obj.of.obj.curve.total),
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap Q (Z.map f) ≫ (e y).hom =
        (e x).hom ≫ markedMapTotalCurveMap P (X.map f)) →
      (∀ x, (e x).hom ≫ (X.obj x).fiber.obj.of.obj.curve.toBase =
          (Z.obj x).fiber.obj.of.obj.curve.toBase ≫ r x ∧
        (∀ a, (Z.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
          r x ≫ (X.obj x).fiber.obj.of.obj.curve.marking a) ∧
        (Z.obj x).fiber.obj.of.obj.map ≫ pullback.fst (p ≫ b) (Z.obj x).base.hom =
          (e x).hom ≫ (X.obj x).fiber.obj.of.obj.map ≫ pullback.fst p (X.obj x).base.hom) →
    ∀ (i : T ⋙ map D.ι ≅ (u ⋙ Z) ⋙ map Q.ι)
      (d : ∀ x, (X.obj (u.obj x)).base.left = (T.obj x).base.left),
      (∀ x, (i.hom.app x).base.left ≫ r (u.obj x) = eqToHom (d x).symm) →
    let X := u ⋙ X
    let Z := T
    ∃ (κ : ∀ x, (X.obj x).fiber.obj.of.obj.curve.total ≅ (Z.obj x).fiber.obj.of.obj.curve.total),
      MarkedMapTotalCurveNatural P D X Z κ ∧ ∀ x,
      let ξ := (Z.obj x).fiber.obj.of.obj
      let ζ := (X.obj x).fiber.obj.of.obj
      let d := eqToHom (d x)
      (κ x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ d ∧
      (∀ i, ζ.curve.marking i ≫ (κ x).hom = d ≫ ξ.curve.marking i) ∧
      (κ x).hom ≫ ξ.map ≫ pullback.fst (p ≫ b) (Z.obj x).base.hom =
        ζ.map ≫ pullback.fst p (X.obj x).base.hom := by
  intro e he he' i d hd A B'
  obtain ⟨a, ha, ha'⟩ := verticalCurveInclusion D Q T (u ⋙ Z) i
  refine ⟨fun x => (a x ≪≫ e (u.obj x)).symm,
    (markedMapTotalCurveNatural_iff P D A B' _).mpr ?_, fun x => ?_⟩
  · intro x y f
    have ha₁ := (markedMapTotalCurveNatural_iff D Q T (u ⋙ Z) a).mp ha x y f
    exact verticalInverseNatural (a x) (a y) (e (u.obj x)) (e (u.obj y))
      _ _ _ ha₁ (he (u.map f))
  · obtain ⟨ht, hm, hf⟩ := ha' x
    obtain ⟨ht', hm', hf'⟩ := he' (u.obj x)
    exact verticalCurveComposite (a x) (e (u.obj x)) _ _ (d x)
      _ _ _ _ _ _ _ _ _ (hd x) ht hm hf ht' hm' hf'

end HodgeAtoms.Stack
