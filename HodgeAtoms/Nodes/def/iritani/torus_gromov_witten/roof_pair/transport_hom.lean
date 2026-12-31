module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.preimage
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.stable_base
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.transport
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.principal_cartesian
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_full_faithful
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torus_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.mixed_quotient_chart_ff.associated.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence


public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans


namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Transport along a pullback is fully faithful at a fixed base coordinate. -/
theorem stableMapTransport_hom {S B Y Z₀ : Scheme.{0}}
    (p : Y ⟶ B) (b : B ⟶ S) (q : Z₀ ⟶ S) (u : Y ⟶ Z₀) (sq : IsPullback u p q b) (n : ℕ) :
    let A := stableMapSlicePseudofunctor p n
    let D := stableMapSlicePseudofunctor q n
    ∀ (α : sliceExtension A ⟶ sliceExtension D),
      let X := sliceExtensionTotalComparison A
      let Z := CoGrothendieck.map α ⋙ sliceExtensionTotalComparison D
      ∀ r : Z ⋙ CoGrothendieck.forget D ≅ X ⋙ CoGrothendieck.forget A ⋙ Over.map b,
      (∀ x, (r.hom.app x).left ≫ (sliceExtensionTotalComparisonProjection A).hom.app x =
        (sliceExtensionTotalComparisonProjection D).hom.app ((CoGrothendieck.map α).obj x)) →
      ∀ e : ∀ x, (Z.obj x).fiber.obj.of.obj.curve.total ≅ (X.obj x).fiber.obj.of.obj.curve.total,
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap (stableMapObjectProperty q n) (Z.map f) ≫ (e y).hom =
        (e x).hom ≫ markedMapTotalCurveMap (stableMapObjectProperty p n) (X.map f)) →
      (∀ x, (e x).hom ≫ (X.obj x).fiber.obj.of.obj.curve.toBase =
          (Z.obj x).fiber.obj.of.obj.curve.toBase ≫ (r.hom.app x).left ∧
        (∀ a, (Z.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
          (r.hom.app x).left ≫ (X.obj x).fiber.obj.of.obj.curve.marking a) ∧
        (Z.obj x).fiber.obj.of.obj.map ≫ pullback.fst q (Z.obj x).base.hom =
          (e x).hom ≫ (X.obj x).fiber.obj.of.obj.map ≫ pullback.fst p (X.obj x).base.hom ≫ u) →
      ∀ (V : Scheme.{0}) (x y : (sliceExtension A).obj ⟨op V⟩),
        ((sliceToBase A).app ⟨op V⟩).toFunctor.obj x =
          ((sliceToBase A).app ⟨op V⟩).toFunctor.obj y →
        Function.Bijective (fun f : x ⟶ y => (α.app ⟨op V⟩).toFunctor.map f) := by
  intro A D α X Z r hr e he hk V x y hxy
  have hl {T₀ : Scheme.{0}} {F₀ : LocallyDiscrete (Over T₀)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
      {u₁ u₂ : (sliceExtension F₀).obj ⟨op V⟩} (k : u₁ ⟶ u₂) :
      ((sliceExtensionTotalComparison F₀).map
        ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F₀) V).map k)).base.left ≫
        eqToHom u₂.property = eqToHom u₁.property :=
    sliceExtensionFibreBase F₀ ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F₀) V).map k) V rfl rfl (by rfl) u₁.property u₂.property
  have hex_ι {F₀ : SchPseudofunctor.{0}} {u₁ u₂ : F₀.obj ⟨op V⟩}
      (c : (⟨V, u₁⟩ : F₀.CoGrothendieck) ⟶ ⟨V, u₂⟩) (hc : c.base = 𝟙 V) :
      ∃ α : u₁ ⟶ u₂, c = (Pseudofunctor.CoGrothendieck.ι F₀ V).map α := by
    have heq : (F₀.map c.base.op.toLoc).toFunctor.obj u₂ =
        (F₀.map (𝟙 ⟨op V⟩)).toFunctor.obj u₂ :=
      congrArg (fun g : V ⟶ V => (F₀.map g.op.toLoc).toFunctor.obj u₂) hc
    let α : u₁ ⟶ u₂ :=
      c.fiber ≫ eqToHom heq ≫ (F₀.mapId ⟨op V⟩).hom.toNatTrans.app u₂
    refine ⟨α, ?_⟩
    apply Pseudofunctor.CoGrothendieck.Hom.ext
    · have hinv : (F₀.mapId ⟨op V⟩).hom.toNatTrans.app u₂ ≫
          (F₀.mapId ⟨op V⟩).inv.toNatTrans.app u₂ = 𝟙 _ :=
        congrArg (fun τ => τ.toNatTrans.app u₂) (F₀.mapId ⟨op V⟩).hom_inv_id
      have h1 : α ≫ (F₀.mapId ⟨op V⟩).inv.toNatTrans.app u₂ =
          c.fiber ≫ eqToHom heq :=
        (Category.assoc _ _ _).trans
          ((congrArg (c.fiber ≫ ·)
            ((Category.assoc _ _ _).trans
              ((congrArg (eqToHom heq ≫ ·) hinv).trans (Category.comp_id _)))))
      exact (Category.comp_id c.fiber).symm.trans
        ((congrArg (c.fiber ≫ ·) (eqToHom_refl _ _).symm).trans
          ((congrArg (c.fiber ≫ ·) (eqToHom_trans heq heq.symm).symm).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ eqToHom heq.symm) h1.symm))))
    · exact hc
  have hrw : (r.hom.app ⟨V, x⟩).left =
      eqToHom (((α.app ⟨op V⟩).toFunctor.obj x).property.trans x.property.symm) := by
    apply (cancel_mono (eqToHom x.property)).mp
    rw [eqToHom_trans]
    exact hr ⟨V, x⟩
  have hrw' : (r.hom.app ⟨V, y⟩).left =
      eqToHom (((α.app ⟨op V⟩).toFunctor.obj y).property.trans y.property.symm) := by
    apply (cancel_mono (eqToHom y.property)).mp
    rw [eqToHom_trans]
    exact hr ⟨V, y⟩
  obtain ⟨hk1x, hkmx, hktx⟩ := hk ⟨V, x⟩
  obtain ⟨hk1y, hkmy, hkty⟩ := hk ⟨V, y⟩
  rw [hrw] at hk1x hkmx
  rw [hrw'] at hk1y hkmy
  have hg : SliceExtension.g x = SliceExtension.g y :=
    congrArg (fun z => z.down.as) hxy
  have hbase : x.val.base = y.val.base :=
    (SliceExtension.base_eq x).trans ((congrArg Over.mk hg).trans (SliceExtension.base_eq y).symm)
  let a : (X.obj ⟨V, x⟩).base ⟶ (X.obj ⟨V, y⟩).base := eqToHom hbase
  have ha : a.left = eqToHom (x.property.trans y.property.symm) := Over.eqToHom_left hbase
  have haw : a.left ≫ (X.obj ⟨V, y⟩).base.hom = (X.obj ⟨V, x⟩).base.hom := (eqToHom hbase).w
  have hinv1 : (e ⟨V, x⟩).inv ≫ (Z.obj ⟨V, x⟩).fiber.obj.of.obj.curve.toBase =
      (X.obj ⟨V, x⟩).fiber.obj.of.obj.curve.toBase ≫
        eqToHom (x.property.trans ((α.app ⟨op V⟩).toFunctor.obj x).property.symm) := by
    have h1 : ((e ⟨V, x⟩).inv ≫ (Z.obj ⟨V, x⟩).fiber.obj.of.obj.curve.toBase) ≫
        eqToHom (((α.app ⟨op V⟩).toFunctor.obj x).property.trans x.property.symm) =
        (X.obj ⟨V, x⟩).fiber.obj.of.obj.curve.toBase := by
      rw [Category.assoc, ← hk1x, Iso.inv_hom_id_assoc]
    apply (cancel_mono
      (eqToHom (((α.app ⟨op V⟩).toFunctor.obj x).property.trans x.property.symm))).mp
    rw [h1, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hinv1y : (e ⟨V, y⟩).inv ≫ (Z.obj ⟨V, y⟩).fiber.obj.of.obj.curve.toBase =
      (X.obj ⟨V, y⟩).fiber.obj.of.obj.curve.toBase ≫
        eqToHom (y.property.trans ((α.app ⟨op V⟩).toFunctor.obj y).property.symm) := by
    have h1 : ((e ⟨V, y⟩).inv ≫ (Z.obj ⟨V, y⟩).fiber.obj.of.obj.curve.toBase) ≫
        eqToHom (((α.app ⟨op V⟩).toFunctor.obj y).property.trans y.property.symm) =
        (X.obj ⟨V, y⟩).fiber.obj.of.obj.curve.toBase := by
      rw [Category.assoc, ← hk1y, Iso.inv_hom_id_assoc]
    apply (cancel_mono
      (eqToHom (((α.app ⟨op V⟩).toFunctor.obj y).property.trans y.property.symm))).mp
    rw [h1, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hmx_inv (i : Fin n) :
      (X.obj ⟨V, x⟩).fiber.obj.of.obj.curve.marking i ≫ (e ⟨V, x⟩).inv =
        eqToHom (x.property.trans ((α.app ⟨op V⟩).toFunctor.obj x).property.symm) ≫
          (Z.obj ⟨V, x⟩).fiber.obj.of.obj.curve.marking i := by
    apply (cancel_mono (e ⟨V, x⟩).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hkmx i,
      ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  refine ⟨?_, ?_⟩
  · intro f₁ f₂ hαf
    have hZ : Z.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f₁) =
        Z.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f₂) :=
      calc Z.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f₁)
          = (sliceExtensionTotalComparison D).map
              ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map
                ((α.app ⟨op V⟩).toFunctor.map f₁)) :=
            (sliceExtensionFibreMapEq D α V f₁ _).mpr rfl
        _ = (sliceExtensionTotalComparison D).map
              ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map
                ((α.app ⟨op V⟩).toFunctor.map f₂)) :=
            congrArg (sliceExtensionTotalComparison D).map
              (congrArg (Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map hαf)
        _ = Z.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f₂) :=
            ((sliceExtensionFibreMapEq D α V f₂ _).mpr rfl).symm
    have hcurve : markedMapTotalCurveMap (stableMapObjectProperty p n)
        (X.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f₁)) =
        markedMapTotalCurveMap (stableMapObjectProperty p n)
          (X.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f₂)) := by
      apply (cancel_epi (e ⟨V, x⟩).hom).mp
      calc (e ⟨V, x⟩).hom ≫ markedMapTotalCurveMap (stableMapObjectProperty p n)
            (X.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f₁))
          = markedMapTotalCurveMap (stableMapObjectProperty q n)
              (Z.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f₁)) ≫
              (e ⟨V, y⟩).hom :=
            (he ((Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f₁)).symm
        _ = markedMapTotalCurveMap (stableMapObjectProperty q n)
              (Z.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f₂)) ≫
              (e ⟨V, y⟩).hom :=
            congrArg (fun φ => markedMapTotalCurveMap (stableMapObjectProperty q n) φ ≫
              (e ⟨V, y⟩).hom) hZ
        _ = (e ⟨V, x⟩).hom ≫ markedMapTotalCurveMap (stableMapObjectProperty p n)
              (X.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f₂)) :=
            he ((Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f₂)
    have hbase' : (X.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f₁)).base.left =
        (X.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f₂)).base.left :=
      (cancel_mono (eqToHom y.property)).mp ((hl f₁).trans (hl f₂).symm)
    have hX : X.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f₁) =
        X.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f₂) :=
      markedMapTotalCurveMap_ext _ _ _ hbase' hcurve
    have := sliceExtensionTotalComparison_isEquivalence A
    have hι := (sliceExtensionTotalComparison A).map_injective hX
    have hf : f₁ ≫ ((sliceExtension A).mapId ⟨op V⟩).inv.toNatTrans.app y =
        f₂ ≫ ((sliceExtension A).mapId ⟨op V⟩).inv.toNatTrans.app y :=
      eq_of_heq (congr_arg_heq Pseudofunctor.CoGrothendieck.Hom.fiber hι)
    exact (cancel_mono (((sliceExtension A).mapId ⟨op V⟩).inv.toNatTrans.app y)).mp hf
  · intro g'
    have hsleft : ((sliceExtensionTotalComparison D).map
        ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')).base.left ≫
        eqToHom ((α.app ⟨op V⟩).toFunctor.obj y).property =
        eqToHom ((α.app ⟨op V⟩).toFunctor.obj x).property := hl g'
    have hsleft' : ((sliceExtensionTotalComparison D).map
        ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')).base.left =
        eqToHom (((α.app ⟨op V⟩).toFunctor.obj x).property.trans
          ((α.app ⟨op V⟩).toFunctor.obj y).property.symm) := by
      apply (cancel_mono (eqToHom ((α.app ⟨op V⟩).toFunctor.obj y).property)).mp
      rw [hsleft, eqToHom_trans]
    have hsc1 : markedMapTotalCurveMap (stableMapObjectProperty q n)
          ((sliceExtensionTotalComparison D).map
            ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')) ≫
          (Z.obj ⟨V, y⟩).fiber.obj.of.obj.curve.toBase =
        (Z.obj ⟨V, x⟩).fiber.obj.of.obj.curve.toBase ≫
          ((sliceExtensionTotalComparison D).map
            ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')).base.left :=
      (markedMapTotalCurveMap_comm (stableMapObjectProperty q n) _).1
    have hsc2 (i : Fin n) : (Z.obj ⟨V, x⟩).fiber.obj.of.obj.curve.marking i ≫
          markedMapTotalCurveMap (stableMapObjectProperty q n)
            ((sliceExtensionTotalComparison D).map
              ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')) =
        ((sliceExtensionTotalComparison D).map
            ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')).base.left ≫
          (Z.obj ⟨V, y⟩).fiber.obj.of.obj.curve.marking i :=
      (markedMapTotalCurveMap_comm (stableMapObjectProperty q n) _).2.1 i
    have hsc3 : markedMapTotalCurveMap (stableMapObjectProperty q n)
          ((sliceExtensionTotalComparison D).map
            ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')) ≫
          (Z.obj ⟨V, y⟩).fiber.obj.of.obj.map ≫ pullback.fst q (Z.obj ⟨V, y⟩).base.hom =
        (Z.obj ⟨V, x⟩).fiber.obj.of.obj.map ≫ pullback.fst q (Z.obj ⟨V, x⟩).base.hom :=
      (markedMapTotalCurveMap_comm (stableMapObjectProperty q n) _).2.2
    have hcu : ((e ⟨V, x⟩).inv ≫ markedMapTotalCurveMap (stableMapObjectProperty q n)
          ((sliceExtensionTotalComparison D).map
            ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')) ≫ (e ⟨V, y⟩).hom) ≫
          (X.obj ⟨V, y⟩).fiber.obj.of.obj.curve.toBase =
        (X.obj ⟨V, x⟩).fiber.obj.of.obj.curve.toBase ≫ a.left := by
      calc ((e ⟨V, x⟩).inv ≫ markedMapTotalCurveMap (stableMapObjectProperty q n)
            ((sliceExtensionTotalComparison D).map
              ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')) ≫ (e ⟨V, y⟩).hom) ≫
            (X.obj ⟨V, y⟩).fiber.obj.of.obj.curve.toBase
          = (e ⟨V, x⟩).inv ≫ ((markedMapTotalCurveMap (stableMapObjectProperty q n)
              ((sliceExtensionTotalComparison D).map
                ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')) ≫
                (Z.obj ⟨V, y⟩).fiber.obj.of.obj.curve.toBase) ≫
              eqToHom (((α.app ⟨op V⟩).toFunctor.obj y).property.trans y.property.symm)) := by
            simp only [Category.assoc]
            rw [hk1y]
        _ = (e ⟨V, x⟩).inv ≫ (((Z.obj ⟨V, x⟩).fiber.obj.of.obj.curve.toBase ≫
              ((sliceExtensionTotalComparison D).map
                ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')).base.left) ≫
              eqToHom (((α.app ⟨op V⟩).toFunctor.obj y).property.trans y.property.symm)) := by
            rw [hsc1]
        _ = (e ⟨V, x⟩).inv ≫ ((Z.obj ⟨V, x⟩).fiber.obj.of.obj.curve.toBase ≫
              eqToHom (((α.app ⟨op V⟩).toFunctor.obj x).property.trans y.property.symm)) := by
            simp only [Category.assoc]
            rw [hsleft', eqToHom_trans]
        _ = ((e ⟨V, x⟩).inv ≫ (Z.obj ⟨V, x⟩).fiber.obj.of.obj.curve.toBase) ≫
              eqToHom (((α.app ⟨op V⟩).toFunctor.obj x).property.trans y.property.symm) := by
            simp only [Category.assoc]
        _ = ((X.obj ⟨V, x⟩).fiber.obj.of.obj.curve.toBase ≫
              eqToHom (x.property.trans ((α.app ⟨op V⟩).toFunctor.obj x).property.symm)) ≫
              eqToHom (((α.app ⟨op V⟩).toFunctor.obj x).property.trans y.property.symm) := by
            rw [hinv1]
        _ = (X.obj ⟨V, x⟩).fiber.obj.of.obj.curve.toBase ≫ a.left := by
            rw [ha, Category.assoc, eqToHom_trans]
    have hmark : ∀ i, (X.obj ⟨V, x⟩).fiber.obj.of.obj.curve.marking i ≫
        ((e ⟨V, x⟩).inv ≫ markedMapTotalCurveMap (stableMapObjectProperty q n)
          ((sliceExtensionTotalComparison D).map
            ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')) ≫ (e ⟨V, y⟩).hom) =
        a.left ≫ (X.obj ⟨V, y⟩).fiber.obj.of.obj.curve.marking i := by
      intro i
      calc (X.obj ⟨V, x⟩).fiber.obj.of.obj.curve.marking i ≫
            ((e ⟨V, x⟩).inv ≫ markedMapTotalCurveMap (stableMapObjectProperty q n)
              ((sliceExtensionTotalComparison D).map
                ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')) ≫ (e ⟨V, y⟩).hom)
          = ((X.obj ⟨V, x⟩).fiber.obj.of.obj.curve.marking i ≫ (e ⟨V, x⟩).inv) ≫
              markedMapTotalCurveMap (stableMapObjectProperty q n)
                ((sliceExtensionTotalComparison D).map
                  ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')) ≫ (e ⟨V, y⟩).hom := by
            simp only [Category.assoc]
        _ = (eqToHom (x.property.trans ((α.app ⟨op V⟩).toFunctor.obj x).property.symm) ≫
              (Z.obj ⟨V, x⟩).fiber.obj.of.obj.curve.marking i) ≫
              markedMapTotalCurveMap (stableMapObjectProperty q n)
                ((sliceExtensionTotalComparison D).map
                  ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')) ≫ (e ⟨V, y⟩).hom := by
            rw [hmx_inv i]
        _ = eqToHom (x.property.trans ((α.app ⟨op V⟩).toFunctor.obj x).property.symm) ≫
              (((sliceExtensionTotalComparison D).map
                ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')).base.left ≫
                (Z.obj ⟨V, y⟩).fiber.obj.of.obj.curve.marking i) ≫ (e ⟨V, y⟩).hom := by
            simp only [Category.assoc]
            rw [← Category.assoc ((Z.obj ⟨V, x⟩).fiber.obj.of.obj.curve.marking i)
                (markedMapTotalCurveMap (stableMapObjectProperty q n)
                  ((sliceExtensionTotalComparison D).map
                    ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g'))) ((e ⟨V, y⟩).hom),
              hsc2 i]
            simp only [Category.assoc]
        _ = eqToHom (x.property.trans ((α.app ⟨op V⟩).toFunctor.obj x).property.symm) ≫
              ((sliceExtensionTotalComparison D).map
                ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')).base.left ≫
              (eqToHom (((α.app ⟨op V⟩).toFunctor.obj y).property.trans y.property.symm) ≫
                (X.obj ⟨V, y⟩).fiber.obj.of.obj.curve.marking i) := by
            simp only [Category.assoc]
            rw [hkmy i]
        _ = a.left ≫ (X.obj ⟨V, y⟩).fiber.obj.of.obj.curve.marking i := by
            rw [ha, hsleft', ← Category.assoc, eqToHom_trans, ← Category.assoc, eqToHom_trans]
    have htgt : ((e ⟨V, x⟩).inv ≫ markedMapTotalCurveMap (stableMapObjectProperty q n)
          ((sliceExtensionTotalComparison D).map
            ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')) ≫ (e ⟨V, y⟩).hom) ≫
          (X.obj ⟨V, y⟩).fiber.obj.of.obj.map ≫ pullback.fst p (X.obj ⟨V, y⟩).base.hom =
        (X.obj ⟨V, x⟩).fiber.obj.of.obj.map ≫ pullback.fst p (X.obj ⟨V, x⟩).base.hom := by
      have hpX : (X.obj ⟨V, x⟩).fiber.obj.of.obj.map ≫
          pullback.fst p (X.obj ⟨V, x⟩).base.hom ≫ p =
          (X.obj ⟨V, x⟩).fiber.obj.of.obj.curve.toBase ≫ (X.obj ⟨V, x⟩).base.hom := by
        rw [pullback.condition, ← Category.assoc, (X.obj ⟨V, x⟩).fiber.obj.of.obj.w]
      have hpY : (X.obj ⟨V, y⟩).fiber.obj.of.obj.map ≫
          pullback.fst p (X.obj ⟨V, y⟩).base.hom ≫ p =
          (X.obj ⟨V, y⟩).fiber.obj.of.obj.curve.toBase ≫ (X.obj ⟨V, y⟩).base.hom := by
        rw [pullback.condition, ← Category.assoc, (X.obj ⟨V, y⟩).fiber.obj.of.obj.w]
      apply sq.hom_ext
      · calc (((e ⟨V, x⟩).inv ≫ markedMapTotalCurveMap (stableMapObjectProperty q n)
              ((sliceExtensionTotalComparison D).map
                ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')) ≫ (e ⟨V, y⟩).hom) ≫
              (X.obj ⟨V, y⟩).fiber.obj.of.obj.map ≫ pullback.fst p (X.obj ⟨V, y⟩).base.hom) ≫ u
            = (e ⟨V, x⟩).inv ≫ markedMapTotalCurveMap (stableMapObjectProperty q n)
                ((sliceExtensionTotalComparison D).map
                  ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')) ≫
                ((Z.obj ⟨V, y⟩).fiber.obj.of.obj.map ≫
                  pullback.fst q (Z.obj ⟨V, y⟩).base.hom) := by
              simp only [Category.assoc]
              rw [← hkty]
          _ = (e ⟨V, x⟩).inv ≫ ((Z.obj ⟨V, x⟩).fiber.obj.of.obj.map ≫
                pullback.fst q (Z.obj ⟨V, x⟩).base.hom) := by
              rw [hsc3]
          _ = (e ⟨V, x⟩).inv ≫ ((e ⟨V, x⟩).hom ≫ (X.obj ⟨V, x⟩).fiber.obj.of.obj.map ≫
                pullback.fst p (X.obj ⟨V, x⟩).base.hom ≫ u) := by
              rw [hktx]
          _ = ((X.obj ⟨V, x⟩).fiber.obj.of.obj.map ≫
                pullback.fst p (X.obj ⟨V, x⟩).base.hom) ≫ u := by
              rw [Iso.inv_hom_id_assoc, Category.assoc]
      · calc (((e ⟨V, x⟩).inv ≫ markedMapTotalCurveMap (stableMapObjectProperty q n)
              ((sliceExtensionTotalComparison D).map
                ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')) ≫ (e ⟨V, y⟩).hom) ≫
              (X.obj ⟨V, y⟩).fiber.obj.of.obj.map ≫ pullback.fst p (X.obj ⟨V, y⟩).base.hom) ≫ p
            = (((e ⟨V, x⟩).inv ≫ markedMapTotalCurveMap (stableMapObjectProperty q n)
                ((sliceExtensionTotalComparison D).map
                  ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')) ≫ (e ⟨V, y⟩).hom) ≫
                (X.obj ⟨V, y⟩).fiber.obj.of.obj.curve.toBase) ≫ (X.obj ⟨V, y⟩).base.hom := by
              simp only [Category.assoc]
              rw [hpY]
          _ = ((X.obj ⟨V, x⟩).fiber.obj.of.obj.curve.toBase ≫ a.left) ≫
                (X.obj ⟨V, y⟩).base.hom := by
              rw [hcu]
          _ = (X.obj ⟨V, x⟩).fiber.obj.of.obj.curve.toBase ≫ (X.obj ⟨V, x⟩).base.hom := by
              rw [Category.assoc, haw]
          _ = ((X.obj ⟨V, x⟩).fiber.obj.of.obj.map ≫
                pullback.fst p (X.obj ⟨V, x⟩).base.hom) ≫ p := by
              simp only [Category.assoc]
              rw [← hpX]
    have hspull := ((exists_markedMapTotalCurveMap_iff (stableMapObjectProperty q n)
      ((sliceExtensionTotalComparison D).map
        ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')).base
      (markedMapTotalCurveMap (stableMapObjectProperty q n)
        ((sliceExtensionTotalComparison D).map
          ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')))).mp
      ⟨_, rfl, rfl⟩).1
    have hpull : IsPullback ((e ⟨V, x⟩).inv ≫ markedMapTotalCurveMap (stableMapObjectProperty q n)
          ((sliceExtensionTotalComparison D).map
            ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')) ≫ (e ⟨V, y⟩).hom)
        (X.obj ⟨V, x⟩).fiber.obj.of.obj.curve.toBase
        (X.obj ⟨V, y⟩).fiber.obj.of.obj.curve.toBase a.left :=
      hspull.of_iso' (e ⟨V, x⟩).symm (e ⟨V, y⟩).symm
        (eqToIso (x.property.trans ((α.app ⟨op V⟩).toFunctor.obj x).property.symm))
        (eqToIso (y.property.trans ((α.app ⟨op V⟩).toFunctor.obj y).property.symm))
        (by simp only [Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id])
        hinv1 hinv1y
        (by show eqToHom (x.property.trans ((α.app ⟨op V⟩).toFunctor.obj x).property.symm) ≫
              ((sliceExtensionTotalComparison D).map
                ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')).base.left =
            a.left ≫ eqToHom (y.property.trans ((α.app ⟨op V⟩).toFunctor.obj y).property.symm)
            rw [ha, hsleft', eqToHom_trans, eqToHom_trans])
    obtain ⟨t, htbase, htcurve⟩ := (exists_markedMapTotalCurveMap_iff (stableMapObjectProperty p n) a
      ((e ⟨V, x⟩).inv ≫ markedMapTotalCurveMap (stableMapObjectProperty q n)
        ((sliceExtensionTotalComparison D).map
          ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')) ≫ (e ⟨V, y⟩).hom)).mpr
      ⟨hpull, hmark, htgt⟩
    have := sliceExtensionTotalComparison_isEquivalence A
    obtain ⟨t', ht'⟩ : ∃ t' : (⟨V, x⟩ : (sliceExtension A).CoGrothendieck) ⟶ ⟨V, y⟩,
        (sliceExtensionTotalComparison A).map t' = t :=
      ⟨(sliceExtensionTotalComparison A).preimage t, (sliceExtensionTotalComparison A).map_preimage t⟩
    have ht'base : t'.base = 𝟙 V := by
      have hml := sliceExtensionTotalComparison_map_base_left A t'
      calc t'.base = eqToHom x.property.symm ≫
            ((sliceExtensionTotalComparison A).map t').base.left ≫ eqToHom y.property :=
          hml.symm
        _ = eqToHom x.property.symm ≫ eqToHom (x.property.trans y.property.symm) ≫
            eqToHom y.property :=
          congrArg (fun f => eqToHom x.property.symm ≫ f ≫ eqToHom y.property)
            (((congrArg (fun φ => φ.base.left) ht').trans (congrArg Over.Hom.left htbase)).trans ha)
        _ = 𝟙 V := by
          simp only [eqToHom_trans]
          exact eqToHom_refl V _
    have hex : ∃ f : x ⟶ y,
        t' = (Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f :=
      hex_ι t' ht'base
    obtain ⟨f, hf⟩ := hex
    refine ⟨f, ?_⟩
    apply (sliceExtensionFibreMapEq D α V f g').mp
    apply markedMapTotalCurveMap_ext (stableMapObjectProperty q n)
    · have h2 : (CoGrothendieck.map α ⋙ sliceExtensionTotalComparison D).map
          ((Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f) =
          (sliceExtensionTotalComparison D).map
            ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map
              ((α.app ⟨op V⟩).toFunctor.map f)) :=
        (sliceExtensionFibreMapEq D α V f _).mpr rfl
      rw [h2]
      exact (cancel_mono (eqToHom ((α.app ⟨op V⟩).toFunctor.obj y).property)).mp
        ((hl ((α.app ⟨op V⟩).toFunctor.map f)).trans hsleft.symm)
    · have hXf : X.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f) = t := by
        rw [← hf]
        exact ht'
      apply (cancel_mono (e ⟨V, y⟩).hom).mp
      calc markedMapTotalCurveMap (stableMapObjectProperty q n)
              (Z.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f)) ≫ (e ⟨V, y⟩).hom
          = (e ⟨V, x⟩).hom ≫ markedMapTotalCurveMap (stableMapObjectProperty p n)
              (X.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f)) :=
            he ((Pseudofunctor.CoGrothendieck.ι (sliceExtension A) V).map f)
        _ = (e ⟨V, x⟩).hom ≫ markedMapTotalCurveMap (stableMapObjectProperty p n) t :=
            congrArg (fun φ => (e ⟨V, x⟩).hom ≫
              markedMapTotalCurveMap (stableMapObjectProperty p n) φ) hXf
        _ = (e ⟨V, x⟩).hom ≫ ((e ⟨V, x⟩).inv ≫ markedMapTotalCurveMap (stableMapObjectProperty q n)
              ((sliceExtensionTotalComparison D).map
                ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')) ≫ (e ⟨V, y⟩).hom) :=
            congrArg ((e ⟨V, x⟩).hom ≫ ·) htcurve
        _ = markedMapTotalCurveMap (stableMapObjectProperty q n)
              ((sliceExtensionTotalComparison D).map
                ((Pseudofunctor.CoGrothendieck.ι (sliceExtension D) V).map g')) ≫ (e ⟨V, y⟩).hom := by
            rw [Iso.hom_inv_id_assoc]

end HodgeAtoms
