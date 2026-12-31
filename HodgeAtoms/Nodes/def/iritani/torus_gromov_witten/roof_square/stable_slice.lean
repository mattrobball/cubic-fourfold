module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.stable_base
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_marked_section

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false

/-- Reindex the target stack on the slice and retain the comparison
of the underlying curves, sections and target maps. -/
theorem stableMapSliceBaseChange {S B Y Z₀ : Scheme.{0}}
    (p : Y ⟶ B) (b : B ⟶ S) (q : Z₀ ⟶ S) (u : Y ⟶ Z₀)
    (sq : IsPullback u p q b) (n : ℕ) :
    let P := stableMapObjectProperty p n
    let Q := stableMapObjectProperty q n
    let A := P.fullsubcategory
    let D := Q.fullsubcategory
    ∃ α : A ⟶ (Over.map b).op.toPseudofunctor.comp D,
      let Z := CoGrothendieck.map α ⋙ coGrothendieckPrecomp (Over.map b) D
      ∃ e : ∀ x, (Z.obj x).fiber.obj.of.obj.curve.total ≅ x.fiber.obj.of.obj.curve.total,
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap Q (Z.map f) ≫ (e y).hom =
        (e x).hom ≫ markedMapTotalCurveMap P f) ∧
      ∀ x, (e x).hom ≫ x.fiber.obj.of.obj.curve.toBase =
          (Z.obj x).fiber.obj.of.obj.curve.toBase ∧
        (∀ a, (Z.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
          x.fiber.obj.of.obj.curve.marking a) ∧
        (Z.obj x).fiber.obj.of.obj.map ≫ pullback.fst q (Z.obj x).base.hom =
          (e x).hom ≫ x.fiber.obj.of.obj.map ≫ pullback.fst p x.base.hom ≫ u := by
  intro P Q A D
  obtain ⟨F, hb, hn, e, he, hk⟩ := stableMapTotalBaseChange p b q u sq n
  let K := Over.map b
  let H := K.op.toPseudofunctor.comp D
  let m : F ⋙ CoGrothendieck.forget D ≅ CoGrothendieck.forget A ⋙ K :=
    NatIso.ofComponents (fun x => eqToIso (hb x)) (fun f => hn f)
  obtain ⟨G, j, hG, hj⟩ := coGrothendieckPrecomp_lift_strict K D F (CoGrothendieck.forget A) m
  have hH : ∀ U : (Over B)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩) := by
    intro U
    constructor
    intro x y f
    exact (ObjectProperty.isoMk (Q.prop ⟨op (K.obj U.unop)⟩) (X := x) (Y := y) (Core.isoMk f.hom.iso)).isIso_hom
  obtain ⟨α, i, hi⟩ := strongTrans_of_fibredFunctor hH G (eqToIso hG)
  let Z := CoGrothendieck.map α ⋙ coGrothendieckPrecomp K D
  let c : Z ≅ F := Functor.isoWhiskerRight i (coGrothendieckPrecomp K D) ≪≫ j
  have hc (x) : (c.hom.app x).base ≫ eqToHom (hb x) = 𝟙 (K.obj x.base) := by
    have h₁ : (i.hom.app x).base ≫ eqToHom (Functor.congr_obj hG x) = 𝟙 x.base := by
      have h := hi x
      rw [eqToIso.hom, eqToHom_app] at h
      exact h
    have h₂ : (j.hom.app x).base =
        K.map (eqToHom (Functor.congr_obj hG x)) ≫ m.inv.app x := by
      apply eq_of_heq
      refine (hj x).trans ?_
      rw [eqToHom_map]
      generalize congrArg K.obj (Functor.congr_obj hG x) = h
      exact (eqToHom_comp_heq _ _).symm
    change (K.map (i.hom.app x).base ≫ (j.hom.app x).base) ≫ m.hom.app x = _
    erw [h₂, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
      ← K.map_comp, h₁, K.map_id]
    rfl
  refine ⟨α, ?_⟩
  let L : D.CoGrothendieck ⥤ Scheme.{0} :=
    { obj := fun x => x.fiber.obj.of.obj.curve.total
      map := fun f => markedMapTotalCurveMap Q f
      map_id := markedMapTotalCurveMap_id Q
      map_comp := markedMapTotalCurveMap_comp Q }
  refine ⟨fun x => L.mapIso (c.app x) ≪≫ e x, ?_, ?_⟩
  · intro x y f
    change L.map (Z.map f) ≫ L.map (c.hom.app y) ≫ _ =
      (L.map (c.hom.app x) ≫ _) ≫ _
    rw [← Category.assoc, ← L.map_comp, c.hom.naturality, L.map_comp, Category.assoc,
      Category.assoc]
    exact congrArg (L.map (c.hom.app x) ≫ ·) (he f)
  · intro x
    obtain ⟨h₁, h₂, h₃⟩ := markedMapTotalCurveMap_comm Q (c.hom.app x)
    obtain ⟨k₁, k₂, k₃⟩ := hk x
    change (markedMapTotalCurveMap Q (c.hom.app x) ≫ _) ≫ _ = _ ∧ _ ∧ _
    refine ⟨?_, ?_, ?_⟩
    · erw [Category.assoc, k₁, ← Category.assoc, h₁, Category.assoc, ← Over.comp_left, hc, Over.id_left, Category.comp_id]
    · intro a
      change _ ≫ markedMapTotalCurveMap Q (c.hom.app x) ≫ (e x).hom = _
      erw [← Category.assoc, h₂, Category.assoc, k₂, ← Category.assoc, ← Over.comp_left, hc, Over.id_left, Category.id_comp]
    · change _ = (markedMapTotalCurveMap Q (c.hom.app x) ≫ (e x).hom) ≫ _
      rw [Category.assoc, ← k₃]
      exact h₃.symm

end HodgeAtoms.Stack
