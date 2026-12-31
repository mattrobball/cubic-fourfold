module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_strong
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_total
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.coordinate
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torsor_translation_twist
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family_transport

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

theorem markedFamilyComparison_of_total {S Y Y' : Scheme.{0}} {p : Y ⟶ S} {q : Y' ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor q n).ObjectProperty) [P.IsClosedUnderMapObj]
    (Q : (markedMapSlicePseudofunctor p n).ObjectProperty) [Q.IsClosedUnderMapObj]
    (u : Y' ⟶ Y)
    (α : sliceExtension P.fullsubcategory ⟶ sliceExtension Q.fullsubcategory)
    (X : (sliceExtension P.fullsubcategory).CoGrothendieck ⥤ P.fullsubcategory.CoGrothendieck)
    (Z : (sliceExtension P.fullsubcategory).CoGrothendieck ⥤ Q.fullsubcategory.CoGrothendieck)
    (hx : X = sliceExtensionTotalComparison P.fullsubcategory)
    (hz : Z = CoGrothendieck.map α ⋙ sliceExtensionTotalComparison Q.fullsubcategory)
    (h : ∃ d : ∀ x, (Z.obj x).fiber.obj.of.obj.curve.total ≅ (X.obj x).fiber.obj.of.obj.curve.total,
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap Q (Z.map f) ≫ (d y).hom =
        (d x).hom ≫ markedMapTotalCurveMap P (X.map f)) ∧
      ∀ x, ∃ h : (Z.obj x).base.left = (X.obj x).base.left,
        let l := eqToHom h
        (d x).hom ≫ (X.obj x).fiber.obj.of.obj.curve.toBase =
          (Z.obj x).fiber.obj.of.obj.curve.toBase ≫ l ∧
        (∀ k, (Z.obj x).fiber.obj.of.obj.curve.marking k ≫ (d x).hom =
          l ≫ (X.obj x).fiber.obj.of.obj.curve.marking k) ∧
        (Z.obj x).fiber.obj.of.obj.map ≫ pullback.fst p (Z.obj x).base.hom =
          (d x).hom ≫ (X.obj x).fiber.obj.of.obj.map ≫ pullback.fst q (X.obj x).base.hom ≫ u) :
    MarkedFamilyComparison Q P α (𝟙 _) u := by
  constructor
  dsimp only
  rw [CoGrothendieck.map_id_eq, Functor.id_comp, ← hx, ← hz]
  exact h

theorem sliceBaseOfTotalParam {S : Scheme.{0}}
    (A D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (hD : ∀ U : Scheme.{0}ᵒᵖ, IsGroupoid ((sliceExtension D).obj ⟨U⟩))
    (F : A.CoGrothendieck ⥤ D.CoGrothendieck) [F.Full] [F.Faithful]
    (hb : ∀ x, (F.obj x).base = x.base)
    (hn : ∀ {x y} (f : x ⟶ y), (F.map f).base ≫ eqToHom (hb y) =
        eqToHom (hb x) ≫ f.base) :
    ∃ α : sliceExtension A ⟶ sliceExtension D,
      (∀ U, (α.app ⟨op U⟩).toFunctor.Full ∧ (α.app ⟨op U⟩).toFunctor.Faithful) ∧
      α ≫ sliceToBase D = sliceToBase A ∧
      ∃ (X : (sliceExtension A).CoGrothendieck ⥤ A.CoGrothendieck)
        (Z : (sliceExtension A).CoGrothendieck ⥤ D.CoGrothendieck),
        X = sliceExtensionTotalComparison A ∧
        Z = CoGrothendieck.map α ⋙ sliceExtensionTotalComparison D ∧
        ∃ (c : Z ≅ X ⋙ F) (a : ∀ x, (Z.obj x).base.left = (X.obj x).base.left),
          ∀ x, (c.hom.app x).base.left ≫ (eqToHom (hb (X.obj x))).left = eqToHom (a x) := by
  obtain ⟨α,hα,hbase,c,hc⟩ := sliceBaseOfTotalEq A D hD F hb hn
  exact ⟨α,hα,hbase,_,_,rfl,rfl,c,
    fun x => ((CoGrothendieck.map α).obj x).fiber.property.trans x.fiber.property.symm, hc⟩

/-- A fully faithful functor on total categories preserving parameters and marked
curves gives a fully faithful transformation of the stacks over the base. -/
@[blueprint "HodgeAtoms.Stack.markedFamilyStrongOfTotal"]
theorem markedFamilyStrongOfTotal {S Y Y' : Scheme.{0}} {p : Y ⟶ S} {q : Y' ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor q n).ObjectProperty) [P.IsClosedUnderMapObj]
    (Q : (markedMapSlicePseudofunctor p n).ObjectProperty) [Q.IsClosedUnderMapObj]
    (u : Y' ⟶ Y)
    (hD : ∀ U : Scheme.{0}ᵒᵖ, IsGroupoid ((sliceExtension Q.fullsubcategory).obj ⟨U⟩))
    (F : P.fullsubcategory.CoGrothendieck ⥤ Q.fullsubcategory.CoGrothendieck)
    [F.Full] [F.Faithful]
    (hb : ∀ x, (F.obj x).base = x.base)
    (hn : ∀ {x y} (f : x ⟶ y), (F.map f).base ≫ eqToHom (hb y) =
        eqToHom (hb x) ≫ f.base)
    (e : ∀ x, (F.obj x).fiber.obj.of.obj.curve.total ≅ x.fiber.obj.of.obj.curve.total)
    (he : ∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap Q (F.map f) ≫ (e y).hom =
        (e x).hom ≫ markedMapTotalCurveMap P f)
    (hk : ∀ x, (e x).hom ≫ x.fiber.obj.of.obj.curve.toBase =
          (F.obj x).fiber.obj.of.obj.curve.toBase ≫ (eqToHom (hb x)).left ∧
        (∀ a, (F.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
          (eqToHom (hb x)).left ≫ x.fiber.obj.of.obj.curve.marking a) ∧
        (F.obj x).fiber.obj.of.obj.map ≫ pullback.fst p (F.obj x).base.hom =
          (e x).hom ≫ x.fiber.obj.of.obj.map ≫ pullback.fst q x.base.hom ≫ u) :
    let A := P.fullsubcategory
    let D := Q.fullsubcategory
    ∃ α : sliceExtension A ⟶ sliceExtension D,
      (∀ U, (α.app ⟨op U⟩).toFunctor.Full ∧ (α.app ⟨op U⟩).toFunctor.Faithful) ∧
      α ≫ sliceToBase D = sliceToBase A ∧ MarkedFamilyComparison Q P α (𝟙 _) u := by
  obtain ⟨α,hα,hbase,X,Z,hx,hz,c,a,hc⟩ :=
    sliceBaseOfTotalParam P.fullsubcategory Q.fullsubcategory hD F hb hn
  exact ⟨α, hα, hbase, markedFamilyComparison_of_total P Q u α X Z hx hz
    (markedCurveComparisonOfIso P Q u F hb e he hk X Z c a hc)⟩

end HodgeAtoms.Stack
