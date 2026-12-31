module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark.api

public section

open CategoryTheory AlgebraicGeometry Limits Opposite MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Compute the evaluation of the associated family at a marking in a
principal chart, allowing for the two changes of test scheme. -/
theorem mixedChartMarkedValue
    (X : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    (i : Fin n) (V B U : Over S) {D Y C : Scheme.{0}} (p : Y ⟶ D) (q : C ⟶ D)
    (u : V ⟶ U) (l : V.left ⟶ C) (b : C ⟶ B.left) (r : B.left ⟶ U.left)
    (hu : u.left = l ≫ b ≫ r)
    (ζ : MarkedMapObject p q n) :
    letI := degreeStableMapProperty_isClosed X n β
    let F := (degreeStableMapProperty X n β).fullsubcategory
    ∀ (y : F.obj ⟨op V⟩) (ξ : F.obj ⟨op B⟩)
      (e : (⟨V,y⟩ : F.CoGrothendieck) ⟶ ⟨B,ξ⟩), e.base.left = l ≫ b →
    ∀ (κ : ζ.of.obj.curve.total ⟶ ξ.obj.of.obj.curve.total)
      (j : ξ.obj.of.obj.curve.total ⟶ (U ⊗ X.over).left)
      (c : (U ⊗ X.over).left ⟶ Y),
      ζ.of.obj.curve.marking i ≫ κ = b ≫ ξ.obj.of.obj.curve.marking i →
      j ≫ (SemiCartesianMonoidalCategory.fst U X.over).left = ξ.obj.of.obj.curve.toBase ≫ r →
      j ≫ (SemiCartesianMonoidalCategory.snd U X.over).left =
        ξ.obj.of.obj.map ≫ pullback.fst X.structureMap B.hom →
      ζ.of.obj.map ≫ pullback.fst p q = κ ≫ j ≫ c →
      (lift u (degreeEvaluationOver X n β V i y)).left ≫ c =
        l ≫ ζ.of.obj.curve.marking i ≫ ζ.of.obj.map ≫ pullback.fst p q := by
  intro F y ξ e he κ j c hm hf hs hc
  have hy : degreeEvaluationOver X n β V i y = e.base ≫ markedMapMark n i ξ.obj := by
    rw [degreeEvaluationOver_eq_markedMapMark]
    exact (markedMapMark_eq_of_hom n i e.fiber.hom).trans (markedMapMark_pull n i e.base ξ.obj)
  have hl : (lift u (degreeEvaluationOver X n β V i y)).left =
      l ≫ b ≫ ξ.obj.of.obj.curve.marking i ≫ j := by
    rw [Over.lift_left]
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      change u.left = _ ≫ (SemiCartesianMonoidalCategory.fst U X.over).left
      rw [Category.assoc, Category.assoc, Category.assoc, hf, ← Category.assoc _ _ r,
        ξ.obj.of.obj.curve.marking_comp_toBase, Category.id_comp, hu]
    · rw [pullback.lift_snd]
      change _ = _ ≫ (SemiCartesianMonoidalCategory.snd U X.over).left
      rw [Category.assoc, Category.assoc, Category.assoc, hs, hy, Over.comp_left, he,
        markedMapMark_left n i ξ.obj, Category.assoc]
  rw [hl, hc, ← Category.assoc _ κ, hm]
  simp only [Category.assoc]

end HodgeAtoms
