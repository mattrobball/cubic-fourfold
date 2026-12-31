module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.curve_rigid
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.total_map

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Transport diagonal rigidity along the Yoneda identification of the
classified marked family with the underlying curve of the stable map. -/
theorem familyCurveVerticalOfDiagonal {C : Type*} [Category* C]
    {B Y : Scheme.{0}} {sY : Y ⟶ B} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (F : C ⥤ (sliceExtension P.fullsubcategory).CoGrothendieck)
    {D : Type*} (δ : D → C)
    (rig : ∀ σ : F ⟶ F, (∀ x, (σ.app x).base = 𝟙 _) →
      (∀ d, σ.app (δ d) = 𝟙 _) → ∀ x, σ.app x = 𝟙 _)
    (W : C ⥤ (markedCurveStack.{0} n).CoGrothendieck) :
    let G := F ⋙ sliceExtensionTotalComparison P.fullsubcategory
    let L := fun x => MarkedCurveSections.familyOf (T := (W.obj x).base) (W.obj x).fiber
    ∀ (τ : ∀ x, (L x).space.left.obj ≅ yoneda.obj (G.obj x).fiber.obj.of.obj.curve.total)
      (_hτ : ∀ {x y} (f : x ⟶ y), markedCurveTotalMap (W.map f) ≫ (τ y).hom =
        (τ x).hom ≫ yoneda.map (markedMapTotalCurveMap P (G.map f)))
      (d : ∀ x, (G.obj x).base.left = (W.obj x).base)
      (_hb : ∀ x, (τ x).hom ≫ yoneda.map ((G.obj x).fiber.obj.of.obj.curve.toBase ≫ eqToHom (d x)) =
        (L x).space.hom.hom)
      (_hm : ∀ x i, yoneda.map (eqToHom (d x)) ≫ ((L x).marking i).hom ≫ (τ x).hom =
        yoneda.map ((G.obj x).fiber.obj.of.obj.curve.marking i))
      (w : W ≅ W), (∀ x, (w.hom.app x).base = 𝟙 _) →
      (∀ x, let ξ := (G.obj x).fiber.obj.of.obj
        markedCurveTotalMap (w.hom.app x) ≫ (τ x).hom ≫
          yoneda.map (ξ.map ≫ pullback.fst sY (G.obj x).base.hom) =
        (τ x).hom ≫ yoneda.map (ξ.map ≫ pullback.fst sY (G.obj x).base.hom)) →
      (∀ i, w.hom.app (δ i) = 𝟙 _) → ∀ x, w.hom.app x = 𝟙 _ := by
  intro G L τ hτ d hb hm w hw hv hd
  let k (x : C) : (L x).space.left.obj ≅ (L x).space.left.obj :=
    ⟨markedCurveTotalMap (w.hom.app x), markedCurveTotalMap (w.inv.app x),
      by rw [← markedCurveTotalMap_comp, w.hom_inv_id_app, markedCurveTotalMap_id],
      by rw [← markedCurveTotalMap_comp, w.inv_hom_id_app, markedCurveTotalMap_id]⟩
  let e (x : C) : (G.obj x).fiber.obj.of.obj.curve.total ≅ (G.obj x).fiber.obj.of.obj.curve.total :=
    yoneda.preimageIso ((τ x).symm ≪≫ k x ≪≫ τ x)
  have he (x : C) : (τ x).hom ≫ yoneda.map (e x).hom =
      markedCurveTotalMap (w.hom.app x) ≫ (τ x).hom := by
    simp only [e, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
      Iso.symm_hom, Iso.hom_inv_id_assoc, k]
  have iden : ∀ x, (e x).hom = 𝟙 _ := by
    refine markedCurveVerticalOfDiagonal P F δ rig e ?_ ?_ ?_
    · intro x y f
      apply yoneda.map_injective
      apply (cancel_epi (τ x).hom).mp
      rw [yoneda.map_comp, yoneda.map_comp, ← Category.assoc, ← hτ, Category.assoc, he,
        ← Category.assoc (τ x).hom, he, Category.assoc, ← hτ, ← Category.assoc, ← Category.assoc,
        ← markedCurveTotalMap_comp, ← markedCurveTotalMap_comp, w.hom.naturality]
    · intro x
      refine ⟨?_, fun i => ?_, ?_⟩
      · apply (cancel_mono (eqToHom (d x))).mp
        apply yoneda.map_injective
        apply (cancel_epi (τ x).hom).mp
        rw [Category.assoc, yoneda.map_comp (e x).hom, ← Category.assoc, he, Category.assoc,
          hb, markedCurveTotalMap_over, hw, yoneda.map_id]
        exact Category.comp_id (L x).space.hom.hom
      · apply yoneda.map_injective
        rw [yoneda.map_comp, ← hm, Category.assoc, Category.assoc, he, ← Category.assoc
          ((L x).marking i).hom, markedCurveTotalMap_marking, hw, yoneda.map_id, Category.id_comp]
      · apply yoneda.map_injective
        apply (cancel_epi (τ x).hom).mp
        rw [yoneda.map_comp (e x).hom, ← Category.assoc, he, Category.assoc]
        exact hv x
    · intro i
      apply yoneda.map_injective
      apply (cancel_epi (τ (δ i)).hom).mp
      rw [he, hd, markedCurveTotalMap_id, yoneda.map_id, Category.comp_id, Category.id_comp]
  intro x
  apply markedCurveTotalMap_ext _ _ (hw x)
  apply (cancel_mono (τ x).hom).mp
  rw [← he, iden, yoneda.map_id, markedCurveTotalMap_id, Category.comp_id, Category.id_comp]

end HodgeAtoms.Stack
