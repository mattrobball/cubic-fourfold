module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.associated_aut
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.slice_rigidity
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.split_cover
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open SemiCartesianMonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)

/-- On an associated chart, a vertical automorphism over a split connected cover
is determined by restriction to the section, via the original family. -/
theorem mixedPrincipalRigidity {D : SchPseudofunctor.{0}}
    (X : Over S) (n : ℕ)
    (P : (markedMapSlicePseudofunctor X.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
    (U : Over S) {B : Scheme.{0}} (Y : Over B)
    (Q : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [Q.IsClosedUnderMapObj]
    (cover : (U ⊗ X).left ⟶ Y.left) (π : U.left ⟶ B)
    (hsq : IsPullback cover (fst U X).left Y.hom π) :
    (∀ {x y : (sliceExtension P.fullsubcategory).CoGrothendieck} (p : y ⟶ x),
      GeometricallyConnected p.base → Flat p.base → LocallyOfFinitePresentation p.base →
      ∀ (s : x ⟶ y), s ≫ p = 𝟙 x →
      ∀ a : y ⟶ y, a.base = 𝟙 _ → s ≫ a = s → a = 𝟙 _) →
    ∀ (f : D ⟶ sliceExtension P.fullsubcategory) (g : D ⟶ sliceExtension Q.fullsubcategory),
      let F := Pseudofunctor.CoGrothendieck.map f ⋙ sliceExtensionTotalComparison P.fullsubcategory
      let G := Pseudofunctor.CoGrothendieck.map g ⋙ sliceExtensionTotalComparison Q.fullsubcategory
      ∀ (u : ∀ x : D.CoGrothendieck, x.base ⟶ U.left)
        (hx : ∀ x, (F.obj x).base.left = x.base) (hy : ∀ x, (G.obj x).base.left = x.base)
        (k : ∀ x, (G.obj x).fiber.obj.of.obj.curve.total ≅ (F.obj x).fiber.obj.of.obj.curve.total),
        MarkedMapTotalCurveNatural Q P G F k →
        (∀ x,
          let ξ := (F.obj x).fiber.obj.of.obj
          let ζ := (G.obj x).fiber.obj.of.obj
          (k x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom ((hy x).trans (hx x).symm) ∧
          (∀ a, ζ.curve.marking a ≫ (k x).hom = eqToHom ((hy x).trans (hx x).symm) ≫ ξ.curve.marking a) ∧
          ∃ j : ξ.curve.total ⟶ (U ⊗ X).left,
            j ≫ (fst U X).left = ξ.curve.toBase ≫ eqToHom (hx x) ≫ u x ∧
            j ≫ (snd U X).left = ξ.map ≫ pullback.fst X.hom (F.obj x).base.hom ∧
            ζ.map ≫ pullback.fst Y.hom (G.obj x).base.hom = (k x).hom ≫ j ≫ cover) →
        let A := Pseudofunctor.CoGrothendieck.map g
        ∀ {x y : D.CoGrothendieck} (p : y ⟶ x),
          GeometricallyConnected p.base → Flat p.base → LocallyOfFinitePresentation p.base →
          ∀ (s : x ⟶ y), s ≫ p = 𝟙 x →
          ∀ a : A.obj y ≅ A.obj y, a.hom.base = 𝟙 _ →
            A.map s ≫ a.hom = A.map s → a.hom = 𝟙 _ := by
  intro rigid f g F G u hx hy k nk chart A x y p hc hf hl s hs
  apply (sliceExtension_vertical_rigid Q.fullsubcategory (A.map s)).mpr
  refine mixedAssociatedAutomorphismLift U X Y cover P Q F G π hsq s (u y)
    (hx y) (hy y) k ((markedMapTotalCurveNatural_iff Q P G F k).mp nk x y s) (chart y) ?_
  let R := Pseudofunctor.CoGrothendieck.map f
  apply (sliceExtension_vertical_rigid P.fullsubcategory (R.map s)).mp
  intro i hi he
  have hsp : R.map s ≫ R.map p = 𝟙 _ := by rw [← R.map_comp, hs, R.map_id]
  exact rigid (R.map p) hc hf hl (R.map s) hsp i.hom hi he

end HodgeAtoms
