module

public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import all HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
import all HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
import all HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
import all HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections
import HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation.degree_zero
import HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product_self_map

/-!
# In class zero a Borel stage has a self-map that identifies all marked projections
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "diag[" Y "," n "," i "]" =>
  (Pi.lift (fun _ : Fin n => Pi.π (fun _ : Fin n => Y) i) :
    (∏ᶜ fun _ : Fin n => Y) ⟶ ∏ᶜ fun _ : Fin n => Y)

/-- The analytic base projection of a power is unchanged by the diagonal self-map. -/
theorem geometricBorelEvaluationProjections_fst_powerDiagonal
    {F : Type} [TopologicalSpace F] [MulAction ℂˣ F]
    (s n : ℕ) (B : Over S) (Y : Over B.left)
    (eB : ComplexPoint B ≃ₜ borelApproximation PUnit s)
    (eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation F s) (i : Fin n) :
    complexAnalytification.map ((Over.map B.hom).map diag[Y, n, i]) ≫
        (geometricBorelEvaluationProjections s n B Y eB eY).1 =
      (geometricBorelEvaluationProjections s n B Y eB eY).1 := by
  ext x
  have h : (Over.map B.hom).map diag[Y, n, i] ≫
      (Over.homMk (∏ᶜ (fun _ : Fin n => Y)).hom rfl :
        (Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => Y)) ⟶ B) =
      Over.homMk (∏ᶜ (fun _ : Fin n => Y)).hom rfl := by
    apply Over.OverMorphism.ext
    exact Over.w diag[Y, n, i]
  exact congrArg eB ((Point.map_comp_apply _ _ x).symm.trans
    (congrArg (fun f => Point.map f x) h))

/-- After the diagonal self-map every analytic marked projection of a power is the chosen one. -/
theorem geometricBorelEvaluationProjections_snd_powerDiagonal
    {F : Type} [TopologicalSpace F] [MulAction ℂˣ F]
    (s n : ℕ) (B : Over S) (Y : Over B.left)
    (eB : ComplexPoint B ≃ₜ borelApproximation PUnit s)
    (eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation F s) (i j : Fin n) :
    complexAnalytification.map ((Over.map B.hom).map diag[Y, n, i]) ≫
        (geometricBorelEvaluationProjections s n B Y eB eY).2 j =
      (geometricBorelEvaluationProjections s n B Y eB eY).2 i := by
  ext x
  have h : (Over.map B.hom).map diag[Y, n, i] ≫
      (Over.map B.hom).map (Pi.π (fun _ : Fin n => Y) j) =
      (Over.map B.hom).map (Pi.π (fun _ : Fin n => Y) i) := by
    rw [← Functor.map_comp, powerDiagonal_π]
  exact congrArg eY ((Point.map_comp_apply _ _ x).symm.trans
    (congrArg (fun f => Point.map f x) h))

/-- On a geometric Borel stage of class zero there is a self-map of the evaluation target, over
the base, after which all marked projections agree with a chosen one and which leaves the
evaluation map unchanged on objects. -/
theorem IsGeometricStableMapBorelStage.exists_self_map
    {Y : SmoothProjectiveComplexVariety} [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)} {s : ℕ}
    {stage : FiniteBorelDescendantStage PUnit n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)}
    (h : IsGeometricStableMapBorelStage Y n β s stage) (hβ : β = 0) (i : Fin n) :
    ∃ c : stage.P ⟶ stage.P,
      complexAnalytification.map c ≫ stage.p = stage.p ∧
      (∀ j, complexAnalytification.map c ≫ stage.pr j = stage.pr i) ∧
      ∀ (U : Scheme.{0}) (x : (stage.M PUnit.unit).X.toSchPseudofunctor.obj ⟨op U⟩),
        ((schemeStackMap c.left).app ⟨op U⟩).toFunctor.obj
          (((stage.ev PUnit.unit).left.app ⟨op U⟩).toFunctor.obj x) =
            ((stage.ev PUnit.unit).left.app ⟨op U⟩).toFunctor.obj x := by
  subst hβ
  obtain ⟨-, _, _, _, r₁, r₀, A, H, _, _, _, _, _, hB, H', _, hSA⟩ := h
  obtain ⟨-, Yb, eB, eY, coordinates, labels, cover, rep, yr, hcoord, hchart, -, -, hInt, hNoeth,
    hProj, hFT, hP, br, ev, marks, lines, inv, hstage_eq⟩ := hSA
  rw [hstage_eq]
  refine ⟨(Over.map _).map diag[Yb, n, i], ?_, fun j => ?_, fun U x => ?_⟩
  · exact geometricBorelEvaluationProjections_fst_powerDiagonal s n _ Yb eB eY i
  · exact geometricBorelEvaluationProjections_snd_powerDiagonal s n _ Yb eB eY i j
  · exact marks.ev_powerDiagonal _ _ _ _ _ _ _ _ _ _ _ _ _ _ i
      (fun j => stableMapChowEvaluation_eq_of_class_zero _ _ _ _ _ j i) U x

end HodgeAtoms
