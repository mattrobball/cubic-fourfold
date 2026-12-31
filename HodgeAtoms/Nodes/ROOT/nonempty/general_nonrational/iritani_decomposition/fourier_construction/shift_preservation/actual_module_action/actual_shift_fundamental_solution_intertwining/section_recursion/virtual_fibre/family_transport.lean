module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_strong
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_total
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.coordinate
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torsor_translation_twist
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- A fully faithful functor of total categories strictly over the slice lifts to a
transformation of slice extensions over the base. -/
theorem sliceBaseOfTotalEq {S : Scheme.{0}}
    (A D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (hD : ∀ U : Scheme.{0}ᵒᵖ, IsGroupoid ((sliceExtension D).obj ⟨U⟩))
    (F : A.CoGrothendieck ⥤ D.CoGrothendieck) [F.Full] [F.Faithful]
    (hb : ∀ x, (F.obj x).base = x.base)
    (hn : ∀ {x y} (f : x ⟶ y), (F.map f).base ≫ eqToHom (hb y) =
        eqToHom (hb x) ≫ f.base) :
    let X := sliceExtensionTotalComparison A
    ∃ α : sliceExtension A ⟶ sliceExtension D,
      (∀ U, (α.app ⟨op U⟩).toFunctor.Full ∧ (α.app ⟨op U⟩).toFunctor.Faithful) ∧
      α ≫ sliceToBase D = sliceToBase A ∧
      ∃ c : CoGrothendieck.map α ⋙ sliceExtensionTotalComparison D ≅ X ⋙ F,
        ∀ x, (c.hom.app x).base.left ≫ (eqToHom (hb (X.obj x))).left =
          eqToHom (((CoGrothendieck.map α).obj x).fiber.property.trans x.fiber.property.symm) := by
  intro X
  let := sliceExtensionTotalComparison_isEquivalence A
  let m : F ⋙ CoGrothendieck.forget D ≅ CoGrothendieck.forget A :=
    NatIso.ofComponents (fun x => eqToIso (hb x)) (fun f => hn f)
  let t : (X ⋙ F) ⋙ totalProj D ≅ CoGrothendieck.forget (sliceExtension A) :=
    Functor.isoWhiskerLeft X (Functor.isoWhiskerRight m (Over.forget S)) ≪≫
      sliceExtensionTotalComparisonProjection A
  obtain ⟨α, hα, c, hc⟩ := sliceExtensionStrongOfTotal hD (X ⋙ F) t
  let Z := CoGrothendieck.map α ⋙ sliceExtensionTotalComparison D
  let r : Z ⋙ CoGrothendieck.forget D ≅ X ⋙ CoGrothendieck.forget A :=
    Functor.isoWhiskerRight c (CoGrothendieck.forget D) ≪≫ Functor.isoWhiskerLeft X m
  have hr : ∀ x, (r.hom.app x).left ≫ (sliceExtensionTotalComparisonProjection A).hom.app x =
      (sliceExtensionTotalComparisonProjection D).hom.app ((CoGrothendieck.map α).obj x) := by
    intro x
    change ((c.hom.app x).base.left ≫ (eqToHom (hb (X.obj x))).left) ≫ _ = _
    rw [Category.assoc]
    exact hc x
  refine ⟨α,hα,?_,?_⟩
  · refine strongTrans_eq_of_pt (P := yoneda.obj S) ?_
    intro V x
    let w : (sliceExtension A).CoGrothendieck := ⟨V,x⟩
    let z := (α.app ⟨op V⟩).toFunctor.obj x
    change SliceExtension.g (F := D) z = SliceExtension.g (F := A) x
    have k : (r.hom.app w).left ≫ eqToHom (show x.val.base.left = V from x.property) =
        eqToHom (show z.val.base.left = V from z.property) := hr w
    apply (cancel_epi (eqToHom (show z.val.base.left = V from z.property))).mp
    rw [eqToHom_comp_sliceExtension_g, ← k, Category.assoc, eqToHom_comp_sliceExtension_g]
    exact (Over.w (r.hom.app w)).symm
  refine ⟨c, fun x => ?_⟩
  apply (cancel_mono (eqToHom x.fiber.property)).mp
  rw [eqToHom_trans]
  exact hr x

theorem markedCurveComparisonOfIso {S Y Y' : Scheme.{0}} {p : Y ⟶ S} {q : Y' ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor q n).ObjectProperty) [P.IsClosedUnderMapObj]
    (Q : (markedMapSlicePseudofunctor p n).ObjectProperty) [Q.IsClosedUnderMapObj]
    (u : Y' ⟶ Y)
    (F : P.fullsubcategory.CoGrothendieck ⥤ Q.fullsubcategory.CoGrothendieck)
    (hb : ∀ x, (F.obj x).base = x.base)
    (e : ∀ x, (F.obj x).fiber.obj.of.obj.curve.total ≅ x.fiber.obj.of.obj.curve.total)
    (he : ∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap Q (F.map f) ≫ (e y).hom =
        (e x).hom ≫ markedMapTotalCurveMap P f)
    (hk : ∀ x, (e x).hom ≫ x.fiber.obj.of.obj.curve.toBase =
          (F.obj x).fiber.obj.of.obj.curve.toBase ≫ (eqToHom (hb x)).left ∧
        (∀ a, (F.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
          (eqToHom (hb x)).left ≫ x.fiber.obj.of.obj.curve.marking a) ∧
        (F.obj x).fiber.obj.of.obj.map ≫ pullback.fst p (F.obj x).base.hom =
          (e x).hom ≫ x.fiber.obj.of.obj.map ≫ pullback.fst q x.base.hom ≫ u)
    {C : Type 1} [Category.{0} C] (X : C ⥤ P.fullsubcategory.CoGrothendieck)
    (Z : C ⥤ Q.fullsubcategory.CoGrothendieck) (c : Z ≅ X ⋙ F)
    (a : ∀ x, (Z.obj x).base.left = (X.obj x).base.left)
    (hc : ∀ x, (c.hom.app x).base.left ≫ (eqToHom (hb (X.obj x))).left = eqToHom (a x)) :
    ∃ d : ∀ x, (Z.obj x).fiber.obj.of.obj.curve.total ≅ (X.obj x).fiber.obj.of.obj.curve.total,
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap Q (Z.map f) ≫ (d y).hom =
        (d x).hom ≫ markedMapTotalCurveMap P (X.map f)) ∧
      ∀ x, ∃ h : (Z.obj x).base.left = (X.obj x).base.left,
        let l := eqToHom h
        (d x).hom ≫ (X.obj x).fiber.obj.of.obj.curve.toBase =
          (Z.obj x).fiber.obj.of.obj.curve.toBase ≫ l ∧
        (∀ k, (Z.obj x).fiber.obj.of.obj.curve.marking k ≫ (d x).hom =
          l ≫ (X.obj x).fiber.obj.of.obj.curve.marking k) ∧
        (Z.obj x).fiber.obj.of.obj.map ≫ pullback.fst p (Z.obj x).base.hom =
          (d x).hom ≫ (X.obj x).fiber.obj.of.obj.map ≫ pullback.fst q (X.obj x).base.hom ≫ u := by
  let L : Q.fullsubcategory.CoGrothendieck ⥤ Scheme.{0} :=
    { obj := fun x => x.fiber.obj.of.obj.curve.total
      map := fun f => markedMapTotalCurveMap Q f
      map_id := markedMapTotalCurveMap_id Q
      map_comp := markedMapTotalCurveMap_comp Q }
  refine ⟨fun x => L.mapIso (c.app x) ≪≫ e (X.obj x), ?_, ?_⟩
  · intro x y f
    change L.map (Z.map f) ≫ L.map (c.hom.app y) ≫ _ =
      (L.map (c.hom.app x) ≫ _) ≫ _
    rw [← Category.assoc, ← L.map_comp, c.hom.naturality, L.map_comp, Category.assoc,
      Category.assoc]
    exact congrArg (L.map (c.hom.app x) ≫ ·) (he (X.map f))
  · intro x
    obtain ⟨h₁, h₂, h₃⟩ := markedMapTotalCurveMap_comm Q (c.hom.app x)
    obtain ⟨k₁, k₂, k₃⟩ := hk (X.obj x)
    have ha := hc x
    refine ⟨a x, ?_⟩
    change (markedMapTotalCurveMap Q (c.hom.app x) ≫ _) ≫ _ = _ ∧ _ ∧ _
    refine ⟨?_, ?_, ?_⟩
    · erw [Category.assoc, k₁, ← Category.assoc, h₁, Category.assoc, ha]
    · intro a
      change _ ≫ markedMapTotalCurveMap Q (c.hom.app x) ≫ (e (X.obj x)).hom = _
      erw [← Category.assoc, h₂, Category.assoc, k₂, ← Category.assoc, ha]
    · change _ = (markedMapTotalCurveMap Q (c.hom.app x) ≫ (e (X.obj x)).hom) ≫ _
      erw [Category.assoc, ← k₃]
      exact h₃.symm

end HodgeAtoms.Stack
