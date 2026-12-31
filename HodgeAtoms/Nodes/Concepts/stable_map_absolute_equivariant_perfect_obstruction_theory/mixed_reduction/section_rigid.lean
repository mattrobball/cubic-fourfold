module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.classifier_rigid
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.section_evaluation
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_total_modification
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)
set_option cleanup.letToHave false

/-- A cell on a classified family preserving the evaluation of every
section is determined by its restriction to the diagonal. -/
theorem familyCurveRigidOfSections {C : SchPseudofunctor.{0}}
    {B Y : Scheme.{0}} {sY : Y ⟶ B} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (F : C.CoGrothendieck ⥤ (sliceExtension P.fullsubcategory).CoGrothendieck)
    {D : Type*} (δ : D → C.CoGrothendieck)
    (rig : ∀ σ : F ⟶ F, (∀ x, (σ.app x).base = 𝟙 _) →
      (∀ d, σ.app (δ d) = 𝟙 _) → ∀ x, σ.app x = 𝟙 _)
    (r : C ⟶ markedCurveStack.{0} n) :
    let W := map r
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
      (w : r ≅ r),
      let ev := fun x => (τ x).hom ≫ yoneda.map ((G.obj x).fiber.obj.of.obj.map ≫
        pullback.fst sY (G.obj x).base.hom)
      (∀ x (s : yoneda.obj x.base ⟶ (L x).space.left.obj),
        s ≫ (L x).space.hom.hom = 𝟙 _ →
        s ≫ (MarkedCurveSections.familyHom (T := x.base)
          (cellAt w.hom ⟨op x.base⟩ x.fiber)).left.hom ≫ ev x = s ≫ ev x) →
      (∀ i, cellAt w.hom ⟨op (δ i).base⟩ (δ i).fiber = 𝟙 _) →
      ∀ x : C.CoGrothendieck, cellAt w.hom ⟨op x.base⟩ x.fiber = 𝟙 _ := by
  intro W G L τ hτ d hb hm w ev hs hd
  let I := fun x : C.CoGrothendieck => ι (markedCurveStack.{0} n) x.base
  let u : W ≅ W := NatIso.ofComponents (fun x =>
    (I x).mapIso (show (W.obj x).fiber ≅ (W.obj x).fiber from
      ⟨cellAt w.hom ⟨op x.base⟩ x.fiber, cellAt w.inv ⟨op x.base⟩ x.fiber,
        congrArg (fun m => cellAt m ⟨op x.base⟩ x.fiber) w.hom_inv_id,
        congrArg (fun m => cellAt m ⟨op x.base⟩ x.fiber) w.inv_hom_id⟩))
    (fun f => coGrothendieck_map_modification_naturality r r w.hom f)
  have hu (x : C.CoGrothendieck) :
      u.hom.app x = (I x).map (cellAt w.hom ⟨op x.base⟩ x.fiber) := rfl
  have hv : ∀ x, markedCurveTotalMap (u.hom.app x) ≫ ev x = ev x := by
    refine familyEvaluationOfSections r Y ev u (fun x => ⟨_, ⟨τ x⟩⟩) ?_ ?_
    · intro x y f
      dsimp only [ev]
      rw [← Category.assoc, hτ, Category.assoc, ← yoneda.map_comp,
        (markedMapTotalCurveMap_comm P (G.map f)).2.2]
    · intro x s h
      rw [hu, markedCurveTotalMap_ι]
      exact hs x s h
  have he := familyCurveVerticalOfDiagonal P F δ rig W τ hτ d hb hm u
    (fun _ => rfl) hv (fun i => by rw [hu, hd]; exact (I (δ i)).map_id _)
  intro x
  have : (I x).Faithful := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful _
  apply (I x).map_injective
  rw [← hu, he]
  exact ((I x).map_id _).symm

end HodgeAtoms.Stack
