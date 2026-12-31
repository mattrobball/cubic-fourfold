module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.curve_transport
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.slice_iso
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.stable_map_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open Pseudofunctor.CoGrothendieck SemiCartesianMonoidalCategory Limits
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Two families of associated maps are isomorphic when the two families of original maps are,
for a common chart parameter. The property of the original maps is arbitrary. -/
theorem associatedFamily_iso_of_family_iso
    {D : StackInGroupoids.{0}} (U X : Over S) (n : ℕ)
    (P : (markedMapSlicePseudofunctor X.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
    {B : Scheme.{0}} (Y : Over B) (cover : (U ⊗ X).left ⟶ Y.left)
    (Q : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [Q.IsClosedUnderMapObj] :
    let C := D.toSchPseudofunctor.CoGrothendieck
    ∀ (u : ∀ x : C, x.base ⟶ U.left)
      (f f' : D.toSchPseudofunctor ⟶ sliceExtension P.fullsubcategory)
      (g g' : D.toSchPseudofunctor ⟶ sliceExtension Q.fullsubcategory),
      (g ≫ sliceToBase Q.fullsubcategory ≅ g' ≫ sliceToBase Q.fullsubcategory) →
      let F := map f ⋙ sliceExtensionTotalComparison P.fullsubcategory
      let F' := map f' ⋙ sliceExtensionTotalComparison P.fullsubcategory
      let G := map g ⋙ sliceExtensionTotalComparison Q.fullsubcategory
      let G' := map g' ⋙ sliceExtensionTotalComparison Q.fullsubcategory
      ∀ (hx : ∀ x, (F.obj x).base.left = x.base) (hx' : ∀ x, (F'.obj x).base.left = x.base)
        (hy : ∀ x, (G.obj x).base.left = x.base) (hy' : ∀ x, (G'.obj x).base.left = x.base)
        (k : ∀ x, (G.obj x).fiber.obj.of.obj.curve.total ≅ (F.obj x).fiber.obj.of.obj.curve.total)
        (k' : ∀ x, (G'.obj x).fiber.obj.of.obj.curve.total ≅ (F'.obj x).fiber.obj.of.obj.curve.total),
        Nonempty (f ≅ f') →
        (∀ {x y} (m : x ⟶ y), markedMapTotalCurveMap Q (G.map m) ≫ (k y).hom =
          (k x).hom ≫ markedMapTotalCurveMap P (F.map m)) →
        (∀ {x y} (m : x ⟶ y), markedMapTotalCurveMap Q (G'.map m) ≫ (k' y).hom =
          (k' x).hom ≫ markedMapTotalCurveMap P (F'.map m)) →

        (∀ x,
          let ξ := (F.obj x).fiber.obj.of.obj
          let ζ := (G.obj x).fiber.obj.of.obj
          (k x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom ((hy x).trans (hx x).symm) ∧
          (∀ a, ζ.curve.marking a ≫ (k x).hom = eqToHom ((hy x).trans (hx x).symm) ≫ ξ.curve.marking a) ∧
          ∃ j : ξ.curve.total ⟶ (U ⊗ X).left,
            j ≫ (fst U X).left = ξ.curve.toBase ≫ eqToHom (hx x) ≫ u x ∧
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
        Nonempty (g ≅ g') := by
  intro C u f f' g g' eg F F' G G' hx hx' hy hy' k k' hf nk nk' chart chart'
  obtain ⟨i, hi⟩ := (slice_family_iso_iff f f').mp hf
  obtain ⟨h, hn⟩ := slice_family_base_eq g g' eg
  obtain ⟨l, hl⟩ := associatedCurveIso_natural U X Y cover P Q F F' G G'
    (fun x => x.base) u hx hx' hy hy' h hn i hi k k' nk nk' chart chart'
  exact (slice_family_iso_iff (F := Q.fullsubcategory) g g').mpr
    ⟨l, fun x => by rw [hl, Over.eqToHom_left]⟩

end HodgeAtoms
