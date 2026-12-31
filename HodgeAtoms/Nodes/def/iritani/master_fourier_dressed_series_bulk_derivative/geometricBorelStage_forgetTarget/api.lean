module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
public import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import all HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
import all HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair

/-!
# Target isomorphism for `stableMapFiniteBorelStage`

For a finite Borel descendant stage built by `stableMapFiniteBorelStage`, its
evaluation target is canonically isomorphic over `Spec ℂ` to the finite product
of the associated bundle over the Borel base, intertwining the analytic base
and marked projections with `geometricBorelEvaluationProjections`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S0" => Spec (CommRingCat.of ℂ)
local notation "G1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A finite Borel descendant stage equal to `stableMapFiniteBorelStage` has an evaluation target
isomorphic over `Spec ℂ` to the `n`-fold fiber product of `Y` over `B`, intertwining its analytic
base and marked evaluation projections with `geometricBorelEvaluationProjections`. -/
theorem stableMapFiniteBorelStage_target_iso {C : Type*}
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
    (B : Over S0) (Yb : Over B.left)
    (eB : ComplexPoint B ≃ₜ borelApproximation PUnit s)
    (eY : ComplexPoint ((Over.map B.hom).obj Yb) ≃ₜ borelApproximation Z s)
    [AlgebraicGeometry.IsIntegral ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Yb)).left]
    [IsLocallyNoetherian ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Yb)).left]
    [IsProjective ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Yb)).hom]
    [LocallyOfFiniteType (((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Yb)).left ↘ S0)]
    (hP : IsSeparatedDMFiniteType
      (schemeOverStack ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Yb))))
    (hM : IsSeparatedDMFiniteType (a.mixed (stackActionQuotientForget G1
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)))
    (base : StackOver S0) (smooth : SmoothAlgebraicStackOfDimension base (s : ℤ))
    (f : StackOver.Hom (a.mixed (stackActionQuotientForget G1
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)) base)
    (E : RelativePerfectObstructionTheory f.left hM.1 smooth.1) (r₁ r₀ : ℕ)
    (H : BehrendFantechiConeWitness hM smooth f E r₁ r₀)
    (br : StackOver.Hom _ (schemeOverStack B))
    (yr : StackOver.Hom (a.mixed (stackActionQuotientForget G1
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action))
      (schemeOverStack ((Over.map B.hom).obj Yb)))
    (ev : StackOver.Hom (a.mixed (stackActionQuotientForget G1
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action))
      (schemeOverStack ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Yb))))
    (evaluation : IsStableMapMixedEvaluationProduct X T hT ρ n β a B Yb hM hP br yr ev)
    (lines : ∀ i : Fin n, {L : StackFiniteLocallyFreeModule (stackActionQuotient G1
        (stableMapEquivariantChowStack X T hT n β ρ).stack
        (stableMapEquivariantChowStack X T hT n β ρ).action).X //
      IsStableMapQuotientMarkedLine X T hT n β ρ i L})
    (invertible : ∀ i, TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (a.mixed (stackActionQuotientForget G1
        (stableMapEquivariantChowStack X T hT n β ρ).stack
        (stableMapEquivariantChowStack X T hT n β ρ).action)).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback (a.toQuotient (stackActionQuotientForget G1
          (stableMapEquivariantChowStack X T hT n β ρ).stack
          (stableMapEquivariantChowStack X T hT n β ρ).action)).left (lines i).val)))
    {stage : FiniteBorelDescendantStage C n s (2 * s) (borelApproximation Z s)
      (borelApproximation PUnit s)}
    (hstage : stage = stableMapFiniteBorelStage X T hT ρ n β a s orientation B Yb eB eY
      hP hM base smooth f E r₁ r₀ H br yr ev evaluation lines invertible) :
    ∃ e : stage.P ≅ (Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Yb),
      complexAnalytification.map e.hom ≫
          (geometricBorelEvaluationProjections s n B Yb eB eY).1 = stage.p ∧
      ∀ i : Fin n,
        complexAnalytification.map e.hom ≫
          (geometricBorelEvaluationProjections s n B Yb eB eY).2 i = stage.pr i := by
  subst hstage
  refine ⟨Iso.refl ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Yb)), ?_, fun i => ?_⟩
  · change complexAnalytification.map (𝟙 ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Yb))) ≫
        (geometricBorelEvaluationProjections s n B Yb eB eY).1 =
      (geometricBorelEvaluationProjections s n B Yb eB eY).1
    rw [CategoryTheory.Functor.map_id]
    exact Category.id_comp _
  · change complexAnalytification.map (𝟙 ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Yb))) ≫
        (geometricBorelEvaluationProjections s n B Yb eB eY).2 i =
      (geometricBorelEvaluationProjections s n B Yb eB eY).2 i
    rw [CategoryTheory.Functor.map_id]
    exact Category.id_comp _

/-- A target comparison morphism between two reindexed finite Borel descendant stages
preserving the analytic base projection and reindexing the marked projections along `u`
is immediately such a morphism between the original stages. -/
theorem FiniteBorelDescendantStage.exists_target_map_of_reindex {C C' : Type*} {k m a b : ℕ}
    {Y B : TopCat.{0}} (A : FiniteBorelDescendantStage C k a b Y B)
    (L : FiniteBorelDescendantStage C m a b Y B) (f : C' → C) (u : Fin m → Fin k)
    (h : ∃ c : (A.reindex f).P ⟶ (L.reindex f).P,
      complexAnalytification.map c ≫ (L.reindex f).p = (A.reindex f).p ∧
      ∀ i, complexAnalytification.map c ≫ (L.reindex f).pr i = (A.reindex f).pr (u i)) :
    ∃ c : A.P ⟶ L.P,
      complexAnalytification.map c ≫ L.p = A.p ∧
      ∀ i, complexAnalytification.map c ≫ L.pr i = A.pr (u i) :=
  h

/-- At fixed stability bound `c`, the underlying Edidin–Graham good pair of `mkStandardStablePair`
is independent of the dimension parameters `v` and `d`. -/
theorem mkStandardStablePair_pair_eq {k : Type*} [Field k] {r : ℕ}
    (v₁ d₁ v₂ d₂ : ℤ) (c : ℕ) (hc₁ : d₁ - v₁ < (c : ℤ)) (hc₂ : d₂ - v₂ < (c : ℤ)) :
    (mkStandardStablePair (k := k) (r := r) v₁ d₁ c hc₁).pair =
      (mkStandardStablePair (k := k) (r := r) v₂ d₂ c hc₂).pair := by
  rfl

end HodgeAtoms
