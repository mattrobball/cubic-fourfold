module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.chart_iso
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open Pseudofunctor.CoGrothendieck SemiCartesianMonoidalCategory Limits
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Compare a chart on one space with the pullback of a chart on a second space, along a map
preserving the common parameter. -/
theorem associatedFamily_iso_precomp_along
    {D D' : StackInGroupoids.{0}} (U X : Over S) (n : ℕ)
    (P : (markedMapSlicePseudofunctor X.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
    {B : Scheme.{0}} (Y : Over B) (cover : (U ⊗ X).left ⟶ Y.left)
    (Q : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [Q.IsClosedUnderMapObj] :
    let C := D.toSchPseudofunctor.CoGrothendieck
    let C' := D'.toSchPseudofunctor.CoGrothendieck
    ∀ (L : D.toSchPseudofunctor ⟶ D'.toSchPseudofunctor) (u : ∀ x : C, x.base ⟶ U.left)
      (u' : ∀ x : C', x.base ⟶ U.left)
      (f : D'.toSchPseudofunctor ⟶ sliceExtension P.fullsubcategory)
      (f' : D.toSchPseudofunctor ⟶ sliceExtension P.fullsubcategory)
      (g : D'.toSchPseudofunctor ⟶ sliceExtension Q.fullsubcategory)
      (g' : D.toSchPseudofunctor ⟶ sliceExtension Q.fullsubcategory),
      (∀ x, u' ((map L).obj x) = u x) →
      ((L ≫ g) ≫ sliceToBase Q.fullsubcategory ≅ g' ≫ sliceToBase Q.fullsubcategory) →
      let F := map f ⋙ sliceExtensionTotalComparison P.fullsubcategory
      let F' := map f' ⋙ sliceExtensionTotalComparison P.fullsubcategory
      let G := map g ⋙ sliceExtensionTotalComparison Q.fullsubcategory
      let G' := map g' ⋙ sliceExtensionTotalComparison Q.fullsubcategory
      ∀ (hx : ∀ x, (F.obj x).base.left = x.base) (hx' : ∀ x, (F'.obj x).base.left = x.base)
        (hy : ∀ x, (G.obj x).base.left = x.base) (hy' : ∀ x, (G'.obj x).base.left = x.base)
        (k : ∀ x, (G.obj x).fiber.obj.of.obj.curve.total ≅ (F.obj x).fiber.obj.of.obj.curve.total)
        (k' : ∀ x, (G'.obj x).fiber.obj.of.obj.curve.total ≅ (F'.obj x).fiber.obj.of.obj.curve.total),
        Nonempty ((L ≫ f) ≅ f') →
        MarkedMapTotalCurveNatural Q P G F k →
        MarkedMapTotalCurveNatural Q P G' F' k' →
        (∀ x,
          let ξ := (F.obj x).fiber.obj.of.obj
          let ζ := (G.obj x).fiber.obj.of.obj
          (k x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom ((hy x).trans (hx x).symm) ∧
          (∀ a, ζ.curve.marking a ≫ (k x).hom = eqToHom ((hy x).trans (hx x).symm) ≫ ξ.curve.marking a) ∧
          ∃ j : ξ.curve.total ⟶ (U ⊗ X).left,
            j ≫ (fst U X).left = ξ.curve.toBase ≫ eqToHom (hx x) ≫ u' x ∧
            j ≫ (snd U X).left = ξ.map ≫ pullback.fst X.hom (F.obj x).base.hom ∧
            ζ.map ≫ pullback.fst Y.hom (G.obj x).base.hom = (k x).hom ≫ j ≫ cover) →
        (∀ x,
          let ξ := (F'.obj x).fiber.obj.of.obj
          let ζ := (G'.obj x).fiber.obj.of.obj
          (k' x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom ((hy' x).trans (hx' x).symm) ∧
          (∀ a, ζ.curve.marking a ≫ (k' x).hom = eqToHom ((hy' x).trans (hx' x).symm) ≫ ξ.curve.marking a) ∧
          ∃ j : ξ.curve.total ⟶ (U ⊗ X).left,
            j ≫ (fst U X).left = ξ.curve.toBase ≫ eqToHom (hx' x) ≫ u x ∧
            j ≫ (snd U X).left = ξ.map ≫ pullback.fst X.hom (F'.obj x).base.hom ∧
            ζ.map ≫ pullback.fst Y.hom (G'.obj x).base.hom = (k' x).hom ≫ j ≫ cover) →
        Nonempty ((L ≫ g) ≅ g') := by
  intro C C' L u u' f f' g g' hu eg F F' G G' hx hx' hy hy' k k' hf nk nk' chart chart'
  have nat := (markedMapTotalCurveNatural_iff Q P G F k).mp nk
  have nat' := (markedMapTotalCurveNatural_iff Q P G' F' k').mp nk'
  let l := map L
  refine associatedFamily_iso_of_family_iso U X n P Y cover Q u (L ≫ f) f' (L ≫ g) g' eg
    (fun x => hx (l.obj x)) hx' (fun x => hy (l.obj x)) hy'
    (fun x => k (l.obj x)) k' hf ?_ (fun m => nat' _ _ m) ?_ chart'
  · intro x y m
    have comp {B : SchPseudofunctor.{0}} (a : D'.toSchPseudofunctor ⟶ B) :
        (map (L ≫ a)).map m = (map a).map (l.map m) := by
      have h := Functor.congr_hom (map_comp_eq L a) m
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
      exact h
    dsimp only [Functor.comp_map]
    rw [comp g, comp f]
    have hn := nat (l.obj x) (l.obj y) (l.map m)
    dsimp only [G, F, Functor.comp_map] at hn
    with_reducible exact hn
  · intro x
    have h := chart (l.obj x)
    have he : u' (l.obj x) = u x := hu x
    dsimp only [G, F, Functor.comp_obj] at h ⊢
    rw [he] at h
    exact h

end HodgeAtoms
