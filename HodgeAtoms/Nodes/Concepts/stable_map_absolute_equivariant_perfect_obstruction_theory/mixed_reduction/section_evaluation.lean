module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.total_map
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Evaluation of a representable family of marked curves can be tested on
sections over all tests. Pulling back along the total space supplies the
universal section. -/
theorem familyEvaluationOfSections {C : SchPseudofunctor.{0}} {n : ℕ}
    (r : C ⟶ markedCurveStack.{0} n) (Y : Scheme.{0}) :
    let W := map r
    let L := fun x => MarkedCurveSections.familyOf (T := (W.obj x).base) (W.obj x).fiber
    ∀ (ev : ∀ x, (L x).space.left.obj ⟶ yoneda.obj Y)
      (w : W ≅ W),
      (∀ x, ∃ Z : Scheme.{0}, Nonempty ((L x).space.left.obj ≅ yoneda.obj Z)) →
      (∀ {x y} (f : x ⟶ y), markedCurveTotalMap (W.map f) ≫ ev y = ev x) →
      (∀ x (s : yoneda.obj x.base ⟶ (L x).space.left.obj),
        s ≫ (L x).space.hom.hom = 𝟙 _ →
        s ≫ markedCurveTotalMap (w.hom.app x) ≫ ev x = s ≫ ev x) →
      ∀ x, markedCurveTotalMap (w.hom.app x) ≫ ev x = ev x := by
  intro W L ev w hrep hn hs x
  obtain ⟨Z, ⟨j⟩⟩ := hrep x
  let g : Z ⟶ x.base := yoneda.preimage (j.inv ≫ (L x).space.hom.hom)
  let y := Pseudofunctor.CoGrothendieck.domainCartesianLift (F := C) x.fiber g
  let f : y ⟶ x := Pseudofunctor.CoGrothendieck.cartesianLift (F := C) x.fiber g
  let a := W.map f
  obtain ⟨φ, hφ, hb, -⟩ := exists_total_iso_of_familyHom (W := (W.obj y).base) a.fiber
  have hg : j.inv ≫ (L x).space.hom.hom = (𝟙 (yoneda.obj Z)) ≫ yoneda.map a.base := by
    change _ = 𝟙 _ ≫ yoneda.map g
    rw [Category.id_comp, show yoneda.map g = _ from yoneda.map_preimage
      (j.inv ≫ (L x).space.hom.hom)]
  let u := pullback.lift j.inv (𝟙 _) hg
  let s : yoneda.obj y.base ⟶ (L y).space.left.obj := u ≫ φ.inv
  have hv : s ≫ (L y).space.hom.hom = 𝟙 _ := by
    dsimp only [s]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (u ≫ ·) ((congrArg (φ.inv ≫ ·) hb.symm).trans
      (φ.inv_hom_id_assoc _))).trans ?_
    exact pullback.lift_snd _ _ _
  have hu : s ≫ markedCurveTotalMap (W.map f) = j.inv := by
    rw [markedCurveTotalMap_def]
    change (u ≫ φ.inv) ≫ (MarkedCurveSections.familyHom a.fiber).left.hom ≫ _ = _
    rw [← hφ, Category.assoc, φ.inv_hom_id_assoc]
    exact pullback.lift_fst _ _ _
  have hw := congrArg markedCurveTotalMap (w.hom.naturality f)
  rw [markedCurveTotalMap_comp, markedCurveTotalMap_comp] at hw
  apply (cancel_epi j.inv).mp
  rw [← hu, Category.assoc, ← Category.assoc (markedCurveTotalMap (W.map f)), hw,
    Category.assoc (markedCurveTotalMap (w.hom.app y)), hn, Category.assoc s, hn]
  exact hs y s hv

end HodgeAtoms.Stack
