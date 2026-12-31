module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Vertical rigidity of the classifying family detects equality on the
underlying marked curves, provided the automorphism fixes evaluation. -/
theorem markedCurveVerticalOfDiagonal {C : Type*} [Category* C]
    {B Y : Scheme.{0}} {sY : Y ⟶ B} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (F : C ⥤ (sliceExtension P.fullsubcategory).CoGrothendieck)
    {D : Type*} (δ : D → C)
    (rig : ∀ σ : F ⟶ F, (∀ x, (σ.app x).base = 𝟙 _) →
      (∀ d, σ.app (δ d) = 𝟙 _) → ∀ x, σ.app x = 𝟙 _) :
    let G := F ⋙ sliceExtensionTotalComparison P.fullsubcategory
    ∀ e : ∀ x, (G.obj x).fiber.obj.of.obj.curve.total ≅ (G.obj x).fiber.obj.of.obj.curve.total,
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap P (G.map f) ≫ (e y).hom =
        (e x).hom ≫ markedMapTotalCurveMap P (G.map f)) →
      (∀ x, let ξ := (G.obj x).fiber.obj.of.obj
        (e x).hom ≫ ξ.curve.toBase = ξ.curve.toBase ∧
        (∀ i, ξ.curve.marking i ≫ (e x).hom = ξ.curve.marking i) ∧
        (e x).hom ≫ ξ.map ≫ pullback.fst sY (G.obj x).base.hom =
          ξ.map ≫ pullback.fst sY (G.obj x).base.hom) →
      (∀ d, (e (δ d)).hom = 𝟙 _) → ∀ x, (e x).hom = 𝟙 _ := by
  intro G e hn he hd
  let J := sliceExtensionTotalComparison P.fullsubcategory
  let _ : J.IsEquivalence := sliceExtensionTotalComparison_isEquivalence _
  have lift (x : C) := markedMapTotalCurveMap_lift P (x := G.obj x) (y := G.obj x)
    rfl (e x) ((he x).1.trans (Category.comp_id _).symm)
    (fun i => ((he x).2.1 i).trans (Category.id_comp _).symm) (he x).2.2
  choose i hi hc using lift
  let σ : F ⟶ F := {
    app := fun x => J.preimage (i x).hom
    naturality := by
      intro x y f
      apply J.map_injective
      rw [J.map_comp, J.map_comp, J.map_preimage, J.map_preimage]
      change G.map f ≫ (i y).hom = (i x).hom ≫ G.map f
      apply markedMapTotalCurveMap_ext P
      · change ((G.map f).base ≫ (i y).hom.base).left = ((i x).hom.base ≫ (G.map f).base).left
        rw [hi, hi, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
      · rw [markedMapTotalCurveMap_comp, markedMapTotalCurveMap_comp, hc, hc, hn] }
  have hs (x : C) : J.map (σ.app x) = (i x).hom := J.map_preimage _
  have hb (x : C) : (σ.app x).base = 𝟙 _ := by
    rw [← sliceExtensionTotalComparison_map_base_left _ (σ.app x), hs, hi]
    change eqToHom (F.obj x).fiber.2.symm ≫ 𝟙 _ ≫ eqToHom (F.obj x).fiber.2 = 𝟙 _
    simp
  have hδ (d : D) : σ.app (δ d) = 𝟙 _ := by
    apply J.map_injective
    rw [hs, J.map_id]
    apply markedMapTotalCurveMap_ext P
    · rw [hi]; rfl
    · rw [hc, hd]
      exact (markedMapTotalCurveMap_id P (G.obj (δ d))).symm
  intro x
  rw [← hc, ← hs, rig σ hb hδ, J.map_id]
  exact markedMapTotalCurveMap_id P (G.obj x)

end HodgeAtoms
