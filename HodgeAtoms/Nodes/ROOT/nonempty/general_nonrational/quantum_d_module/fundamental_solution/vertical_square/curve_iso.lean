module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_stable_comparison
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.curve_inclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.slice_cell.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.family_curve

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

theorem verticalSliceCompositeBase {S B : Scheme.{0}}
    {F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (α : sliceExtension F ⟶ sliceExtension G)
    (x : (sliceExtension F).CoGrothendieck)
    {U : Scheme.{0}} (h : U = x.base)
    (f : U ⟶ ((sliceExtensionTotalComparison G).obj ((map α).obj x)).base.left)
    (g : ((sliceExtensionTotalComparison G).obj ((map α).obj x)).base.left ⟶
      ((sliceExtensionTotalComparison F).obj x).base.left)
    (hf : f = eqToHom (h.trans ((map α).obj x).fiber.2.symm))
    (hg : g ≫ (sliceExtensionTotalComparisonProjection F).hom.app x =
       (sliceExtensionTotalComparisonProjection G).hom.app ((map α).obj x)) :
    f ≫ g = eqToHom (x.fiber.2.trans h.symm).symm := by
  have hg' : g ≫ eqToHom x.fiber.2 = eqToHom ((map α).obj x).fiber.2 := hg
  rw [← cancel_mono (eqToHom x.fiber.2), Category.assoc, hg', hf, eqToHom_trans, eqToHom_trans]

/-- The comparison with the absolute stable map identifies the source curves
over the test schemes, preserving the markings and evaluation into the target. -/
theorem verticalFamilyCurveOnSlice {S B Y : Scheme.{0}} (p : Y ⟶ B) (b : B ⟶ S) (n : ℕ)
    (P : (markedMapSlicePseudofunctor p n).ObjectProperty) [P.IsClosedUnderMapObj]
    (Q D : (markedMapSlicePseudofunctor (p ≫ b) n).ObjectProperty)
    [Q.IsClosedUnderMapObj] [D.IsClosedUnderMapObj] {C : SchPseudofunctor.{0}}
    (Φ : C ⟶ sliceExtension P.fullsubcategory)
    (k : C ⟶ sliceExtension D.fullsubcategory)
    (α : sliceExtension P.fullsubcategory ⟶ sliceExtension Q.fullsubcategory) :
    let X := sliceExtensionTotalComparison P.fullsubcategory
    let Z := CoGrothendieck.map α ⋙ sliceExtensionTotalComparison Q.fullsubcategory
    ∀ (r : Z ⋙ CoGrothendieck.forget Q.fullsubcategory ≅ X ⋙ CoGrothendieck.forget P.fullsubcategory ⋙ Over.map b),
      (∀ x, (r.hom.app x).left ≫ (sliceExtensionTotalComparisonProjection P.fullsubcategory).hom.app x =
        (sliceExtensionTotalComparisonProjection Q.fullsubcategory).hom.app ((CoGrothendieck.map α).obj x)) →
    ∀ (e : ∀ x, (Z.obj x).fiber.obj.of.obj.curve.total ≅ (X.obj x).fiber.obj.of.obj.curve.total),
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap Q (Z.map f) ≫ (e y).hom =
        (e x).hom ≫ markedMapTotalCurveMap P (X.map f)) →
      (∀ x, (e x).hom ≫ (X.obj x).fiber.obj.of.obj.curve.toBase =
          (Z.obj x).fiber.obj.of.obj.curve.toBase ≫ (r.hom.app x).left ∧
        (∀ a, (Z.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
          (r.hom.app x).left ≫ (X.obj x).fiber.obj.of.obj.curve.marking a) ∧
        (Z.obj x).fiber.obj.of.obj.map ≫ pullback.fst (p ≫ b) (Z.obj x).base.hom =
          (e x).hom ≫ (X.obj x).fiber.obj.of.obj.map ≫ pullback.fst p (X.obj x).base.hom) →
    Nonempty (k ≫ sliceExtensionMap D.ι ≅ (Φ ≫ α) ≫ sliceExtensionMap Q.ι) →
    let X := map Φ ⋙ sliceExtensionTotalComparison P.fullsubcategory
    let Z := map k ⋙ sliceExtensionTotalComparison D.fullsubcategory
    ∃ (hx : ∀ x, (X.obj x).base.left = x.base) (hz : ∀ x, (Z.obj x).base.left = x.base)
      (κ : ∀ x, (X.obj x).fiber.obj.of.obj.curve.total ≅ (Z.obj x).fiber.obj.of.obj.curve.total),
      MarkedMapTotalCurveNatural P D X Z κ ∧ ∀ x,
      let ξ := (Z.obj x).fiber.obj.of.obj
      let ζ := (X.obj x).fiber.obj.of.obj
      let d := eqToHom ((hx x).trans (hz x).symm)
      (κ x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ d ∧
      (∀ i, ζ.curve.marking i ≫ (κ x).hom = d ≫ ξ.curve.marking i) ∧
      (κ x).hom ≫ ξ.map ≫ pullback.fst (p ≫ b) (Z.obj x).base.hom =
        ζ.map ≫ pullback.fst p (X.obj x).base.hom := by
  dsimp only
  intro r hr e he he' h
  refine Exists.elim (verticalCompositeSliceCell k Φ α D.ι Q.ι h.some) fun i hi => ?_
  refine ⟨fun x => ((map Φ).obj x).fiber.2, fun x => ((map k).obj x).fiber.2, ?_⟩
  exact verticalFamilyCurveAlong p b n P Q D (map Φ)
    (sliceExtensionTotalComparison P.fullsubcategory)
    (map α ⋙ sliceExtensionTotalComparison Q.fullsubcategory)
    (map k ⋙ sliceExtensionTotalComparison D.fullsubcategory)
    (fun x => (r.hom.app x).left) e he he' i
    (fun x => ((map Φ).obj x).fiber.2.trans ((map k).obj x).fiber.2.symm)
    (fun x => verticalSliceCompositeBase α ((map Φ).obj x) ((map k).obj x).fiber.2
      (i.hom.app x).base.left (r.hom.app ((map Φ).obj x)).left (hi x) (hr ((map Φ).obj x)))

/-- The comparison with the absolute stable map identifies the source curves
over the test schemes, preserving the markings and evaluation into the target. -/
theorem verticalFamilyCurveIso {S B Y : Scheme.{0}} (p : Y ⟶ B) (b : B ⟶ S) (n : ℕ)
    (m : Fin n) (D : (markedMapSlicePseudofunctor (p ≫ b) n).ObjectProperty)
    [D.IsClosedUnderMapObj] {C : SchPseudofunctor.{0}}
    (Φ : C ⟶ sliceExtension (stableMapObjectProperty p n).fullsubcategory)
    (k : C ⟶ sliceExtension D.fullsubcategory) :
    let P := stableMapObjectProperty p n
    let Q := stableMapObjectProperty (p ≫ b) n
    let α := (verticalStableMapComparison p b n m).choose
    Nonempty (k ≫ sliceExtensionMap D.ι ≅ (Φ ≫ α) ≫ sliceExtensionMap Q.ι) →
    let X := map Φ ⋙ sliceExtensionTotalComparison P.fullsubcategory
    let Z := map k ⋙ sliceExtensionTotalComparison D.fullsubcategory
    ∃ (hx : ∀ x, (X.obj x).base.left = x.base) (hz : ∀ x, (Z.obj x).base.left = x.base)
      (κ : ∀ x, (X.obj x).fiber.obj.of.obj.curve.total ≅ (Z.obj x).fiber.obj.of.obj.curve.total),
      MarkedMapTotalCurveNatural P D X Z κ ∧ ∀ x,
      let ξ := (Z.obj x).fiber.obj.of.obj
      let ζ := (X.obj x).fiber.obj.of.obj
      let d := eqToHom ((hx x).trans (hz x).symm)
      (κ x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ d ∧
      (∀ i, ζ.curve.marking i ≫ (κ x).hom = d ≫ ξ.curve.marking i) ∧
      (κ x).hom ≫ ξ.map ≫ pullback.fst (p ≫ b) (Z.obj x).base.hom =
        ζ.map ≫ pullback.fst p (X.obj x).base.hom := by
  dsimp only
  intro h
  refine Exists.elim (verticalStableMapComparison p b n m).choose_spec.2 fun r hr => ?_
  refine Exists.elim hr.2 fun e he => ?_
  exact verticalFamilyCurveOnSlice p b n (stableMapObjectProperty p n)
    (stableMapObjectProperty (p ≫ b) n) D Φ k (verticalStableMapComparison p b n m).choose
    r hr.1 e he.1 he.2.1 h

end HodgeAtoms.Stack
