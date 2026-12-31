module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
import all HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage

/-! # Transport API for `stableMapFiniteBorelStage` points -/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S0" => Spec (CommRingCat.of ℂ)
local notation "G1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- For a finite Borel descendant stage equal to `stableMapFiniteBorelStage`, the target,
mixed object and evaluation point transport to the built ones, and the stage projections
agree with the geometric Borel evaluation projections after transport. -/
theorem stableMapFiniteBorelStage_point_transport {C : Type*}
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S0)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [AlgebraicGeometry.Flat T.X.hom]
    [LocallyOfFinitePresentation T.X.hom]
    (ρ : G1 ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z]
    (s : ℕ) [T2Space (borelApproximation PUnit s)] [CompactSpace (borelApproximation PUnit s)]
    [ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit s)]
    (orientation : TauCeti.HomologicalOrientation (borelApproximation PUnit s) (Fin (2 * s) → ℝ) (2 * s))
    (B : Over S0) (Y : Over B.left)
    (eB : ComplexPoint B ≃ₜ borelApproximation PUnit s)
    (eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation Z s) :
    let X₀ := stableMapEquivariantChowStack X T hT n β ρ
    let q := stackActionQuotientForget G1 X₀.stack X₀.action
    let M := a.mixed q
    let target := schemeActionEquivariantChowStack T X.over ρ
    let z := stackActionQuotientForget G1 target.stack target.action
    let P := (Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => Y))
    ∀ [AlgebraicGeometry.IsIntegral P.left] [IsLocallyNoetherian P.left]
      [IsProjective P.hom] [LocallyOfFiniteType (P.left ↘ S0)]
      (hP : IsSeparatedDMFiniteType (schemeOverStack P)) (hM : IsSeparatedDMFiniteType M)
      (base : StackOver S0) (smooth : SmoothAlgebraicStackOfDimension base (s : ℤ))
      (f : StackOver.Hom M base)
      (E : RelativePerfectObstructionTheory f.left hM.1 smooth.1) (r₁ r₀ : ℕ)
      (H : BehrendFantechiConeWitness hM smooth f E r₁ r₀)
      (br : StackOver.Hom _ (schemeOverStack B))
      (yr : StackOver.Hom (a.mixed z) (schemeOverStack ((Over.map B.hom).obj Y)))
      (ev : StackOver.Hom M (schemeOverStack P))
      (evaluation : IsStableMapMixedEvaluationProduct X T hT ρ n β a B Y hM hP br yr ev)
      (lines : ∀ i : Fin n, {L : StackFiniteLocallyFreeModule (stackActionQuotient G1 X₀.stack X₀.action).X //
        IsStableMapQuotientMarkedLine X T hT n β ρ i L})
      (invertible : ∀ i, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback (a.toQuotient q).left (lines i).val)))
      (stage : FiniteBorelDescendantStage C n s (2 * s) (borelApproximation Z s)
        (borelApproximation PUnit s))
      (_hstage : stage = stableMapFiniteBorelStage X T hT ρ n β a s orientation B Y eB eY
        hP hM base smooth f E r₁ r₀ H br yr ev evaluation lines invertible)
      (c : C)
      (m : (stage.M c).X.toSchPseudofunctor.obj ⟨op S0⟩)
      (_hm : (stage.M c).str m = 𝟙 S0),
      ∃ (m' : M.X.toSchPseudofunctor.obj ⟨op S0⟩) (_hm' : M.str m' = 𝟙 S0)
        (hPeq : stage.P = P) (hMeq : stage.M c = M),
        (∀ (k : Fin n) (x : ComplexPoint stage.P), stage.pr k x =
          (geometricBorelEvaluationProjections s n B Y eB eY).2 k
            (Point.map (eqToHom hPeq) x)) ∧
        (∀ (x : ComplexPoint stage.P), stage.p x =
          (geometricBorelEvaluationProjections s n B Y eB eY).1
            (Point.map (eqToHom hPeq) x)) ∧
        ((((stage.ev c).left.app ⟨op S0⟩).toFunctor.obj m).down.as ≫ (eqToHom hPeq).left =
          ((ev.left.app ⟨op S0⟩).toFunctor.obj m').down.as) ∧
        (m' = (((eqToHom (congrArg StackOver.toOver hMeq)).left.app ⟨op S0⟩).toFunctor.obj m)) := by
  intro X₀ q M target z P _ _ _ _ hP hM base smooth f E r₁ r₀ H br yr ev evaluation lines
    invertible stage hstage c m hm
  subst hstage
  refine ⟨m, hm, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro k x; rfl
  · intro x; rfl
  · rfl
  · rfl

end HodgeAtoms
