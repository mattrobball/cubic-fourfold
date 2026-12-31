module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.general
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.smooth_integral_complex_points_connected
import HodgeAtoms.Nodes.change.geometric_borel_correlator_slot_linear
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.hat_surjective.loop_degree

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

open scoped Classical in
/-- The bulk derivative of the dressed unit from the five explicit geometric
correlator relations: string equation, degree-zero unit insertion, unstable
two-point vanishing, graded neighbour symmetry of bulk insertions, and
homogeneity in the first insertion. -/
theorem masterFourierDressedSeries_bulk_derivative_of_relations
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    let A := Polynomial ℂ
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 →
      (∀ i q, q ≠ degree i → (b i) q = 0) →
      ∀ (f : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ),
        MasterFourierDressedSeries X I g N b degree
          (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) 1 else 0) f →
        (∀ (B : H ≃ₗ[A] Module.Dual A H)
          (cor : D → ℕ → List H → Module.Dual A H),
          letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
              (masterEquivariantTarget X I).over := masterTargetModObj g
          letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
            masterTargetMulAction g
          letI : ModObj (T).X (masterEquivariantTarget X I).over := g.action
          letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
            complexPoint_continuousSMul (masterEquivariantTarget X I).over
          GeometricBorelFundamentalSolutionInputs (masterEquivariantTarget X I) B cor →
          (∀ (d' : D) (k : ℕ) (x : H) (w : List H),
            cor d' (k + 1) ((1 : H) :: x :: w) = cor d' k (x :: w)) ∧
          (∀ (d' : D) (x : H) (w : List H),
            cor d' 0 ((1 : H) :: x :: w) =
              if d' = 0 ∧ w = [] then B x else 0) ∧
          (∀ (k : ℕ) (x : H), cor 0 k [x] = 0) ∧
          (∀ (d' : D) (k : ℕ) (pre : List H)
            (l₁ : List (Fin N ×ₗ ℕ)) (x y : Fin N ×ₗ ℕ) (l₂ : List (Fin N ×ₗ ℕ)),
            cor d' k (pre ++ (l₁ ++ x :: y :: l₂).map
                (fun a' : Fin N ×ₗ ℕ =>
                  ((Polynomial.X : Polynomial ℂ) ^ (ofLex a').2) • b (ofLex a').1)) =
              ((-1 : Polynomial ℂ) ^
                (if (fun a' => decide (degree (ofLex a').1 % 2 = 1)) x = true ∧
                  (fun a' => decide (degree (ofLex a').1 % 2 = 1)) y = true then 1 else 0)) •
                cor d' k (pre ++ (l₁ ++ y :: x :: l₂).map
                  (fun a' : Fin N ×ₗ ℕ =>
                    ((Polynomial.X : Polynomial ℂ) ^ (ofLex a').2) • b (ofLex a').1)))) →
        ∀ a : Fin N ×ₗ ℕ,
          MasterFourierDressedSeries X I g N b degree
            (fun d m => if d = 0 ∧ m = 0 then
              Finsupp.single (a.1, 0) (Polynomial.X ^ a.2) else 0)
            (fun d m => fourierLeftBulkCoefficient
              (fun c : Fin N ×ₗ ℕ => 2 - (degree c.1 : ℤ) - 2 * (c.2 : ℤ)) a m •
              (localizedZ F * f d (m + Finsupp.single a 1))) := by
  dsimp only
  intro b one degree hb1 hdeg f hf hrel a
  have : IsProjective (W[X.over,I]).hom :=
    (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
      (masterEquivariantTarget X I).over := masterTargetModObj g
  letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTargetMulAction g
  letI : ModObj (T).X (masterEquivariantTarget X I).over := g.action
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    complexPoint_continuousSMul (masterEquivariantTarget X I).over
  obtain ⟨ω, B, cor, hgeo, hexp⟩ :=
    (masterFourierDressedSeries_iff X I g N b degree _ f).mp hf
  obtain ⟨hS1u, hS0u, hS2u, hPu⟩ := hrel B cor hgeo
  letI := effectiveCurveAntidiagonal (W[X.over,I]).hom ω
  refine (masterFourierDressedSeries_iff X I g N b degree _ _).mpr ⟨ω, B, cor, hgeo, ?_⟩
  intro d m
  -- The unit basis index has degree zero.
  have hdeg0 : degree one = 0 := by
    by_contra hne
    have h0 := hdeg one 0 (Ne.symm hne)
    rw [hb1] at h0
    have hW := masterBlowupStableMapTarget X I
    haveI : AlgebraicGeometry.IsIntegral (W[X.over,I]).left := hW.1
    haveI : Smooth (W[X.over,I]).hom := hW.2.1
    obtain ⟨x⟩ := (smoothIntegralComplexPointsConnected (W[X.over,I])).1
    have hne0 : (1 : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) 0 ≠ 0 := by
      intro hh
      have h00 : (borelApproximation (ComplexPoint W[X.over,I]) 0).singularCohomologyZeroOne
          (k := ℂ) = 0 := by
        rw [← borelCohomologyGRing_one ℂ (ComplexPoint W[X.over,I])]
        rw [DirectSum.one_def, DirectSum.of_eq_same] at hh
        exact hh
      let v : Units.nonZeroSubMul ℂ (Fin (0 + 1) → ℂ) :=
        ⟨fun _ => 1, fun hh' => one_ne_zero (congrFun hh' 0)⟩
      let x0 : borelApproximation (ComplexPoint W[X.over,I]) 0 := Quotient.mk _ (v, x)
      have h2 := TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne (k := ℂ) x0
      rw [h00, map_zero] at h2
      exact zero_ne_one h2
    exact hne0 h0
  have honeOdd : (fun i => decide (degree i % 2 = 1)) one = false := by
    simp [hdeg0]
  -- The left Fourier coefficient only sees the parity of the weight.
  have hOdd : ∀ c : Fin N ×ₗ ℕ,
      Odd (2 - (degree c.1 : ℤ) - 2 * (c.2 : ℤ)) ↔
        decide (degree (ofLex c).1 % 2 = 1) = true := by
    intro c
    show Odd (2 - (degree (ofLex c).1 : ℤ) - 2 * ((ofLex c).2 : ℤ)) ↔
      decide (degree (ofLex c).1 % 2 = 1) = true
    simp only [decide_eq_true_eq, Int.odd_iff]
    constructor <;> intro h <;> omega
  have hFL : ∀ (a' : Fin N ×ₗ ℕ) (m' : (Fin N ×ₗ ℕ) →₀ ℕ),
      fourierLeftBulkCoefficient
          (fun c : Fin N ×ₗ ℕ => 2 - (degree c.1 : ℤ) - 2 * (c.2 : ℤ)) a' m' =
        fourierLeftBulkCoefficient
          (fun c : Fin N ×ₗ ℕ => if decide (degree (ofLex c).1 % 2 = 1) then (1 : ℤ) else 0)
          a' m' := by
    intro a' m'
    have hpar : ∀ c : Fin N ×ₗ ℕ,
        Odd ((fun c : Fin N ×ₗ ℕ => if decide (degree (ofLex c).1 % 2 = 1) then (1 : ℤ) else 0) c) ↔
          Odd (2 - (degree c.1 : ℤ) - 2 * (c.2 : ℤ)) := by
      intro c
      by_cases hc : decide (degree (ofLex c).1 % 2 = 1) = true
      · simp [hc, (hOdd c).mpr hc]
      · have hco : ¬ Odd (2 - (degree c.1 : ℤ) - 2 * (c.2 : ℤ)) := by
          rw [hOdd c]
          exact fun h => hc h
        simp [hc, hco]
    rw [fourierLeftBulkCoefficient_def, fourierLeftBulkCoefficient_def]
    have hex : (∃ i, Odd (2 - (degree i.1 : ℤ) - 2 * (i.2 : ℤ)) ∧
          1 < m' i + Finsupp.single a' 1 i) ↔
        (∃ i, Odd ((fun c : Fin N ×ₗ ℕ => if decide (degree (ofLex c).1 % 2 = 1) then (1 : ℤ) else 0) i) ∧
          1 < m' i + Finsupp.single a' 1 i) := by
      apply exists_congr
      intro i
      exact and_congr ((hpar i).symm) Iff.rfl
    by_cases h : ∃ i, Odd (2 - (degree i.1 : ℤ) - 2 * (i.2 : ℤ)) ∧
        1 < m' i + Finsupp.single a' 1 i
    · rw [if_pos h, if_pos (hex.mp h)]
    · rw [if_neg h, if_neg (fun hh => h (hex.mpr hh))]
      by_cases ha : Odd (2 - (degree a'.1 : ℤ) - 2 * (a'.2 : ℤ))
      · rw [if_pos ha, if_pos ((hpar a').mpr ha)]
        congr 1
        congr 1
        apply Finsupp.sum_congr
        intro i _
        simp only [hpar i]
      · rw [if_neg ha, if_neg (fun hh => ha ((hpar a').mp hh))]
  -- Geometric relations for the correlators, taken as explicit hypotheses.
  have hS1 : ∀ (d' : effectiveNumericalCurveClasses (W[X.over,I]).hom) (k : ℕ)
      (x : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)
      (w : List (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)),
      cor d' (k + 1) (((fun i => b i) one) :: x :: w) = cor d' k (x :: w) := by
    intro d' k x w
    show cor d' (k + 1) (b one :: x :: w) = cor d' k (x :: w)
    rw [hb1]
    exact hS1u d' k x w
  have hS0 : ∀ (d' : effectiveNumericalCurveClasses (W[X.over,I]).hom)
      (x : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)
      (w : List (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)),
      cor d' 0 (((fun i => b i) one) :: x :: w) =
        if d' = 0 ∧ w = [] then B x else 0 := by
    intro d' x w
    show cor d' 0 (b one :: x :: w) = if d' = 0 ∧ w = [] then B x else 0
    rw [hb1]
    exact hS0u d' x w
  have hS2 : ∀ (k : ℕ) (x : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ),
      cor 0 k [x] = 0 :=
    hS2u
  have hP := hPu
  have hfirst : ∀ (d' : effectiveNumericalCurveClasses (W[X.over,I]).hom) (k : ℕ)
      (p : Polynomial ℂ) (x : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)
      (xs : List (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)),
      cor d' k ((p • x) :: xs) = p • cor d' k (x :: xs) := by
    intro d' k p x xs
    have hslot := (geometricBorelCorrelator_slot_linear (masterEquivariantTarget X I)
      B cor hgeo).2 d' k [] p x xs
    exact hslot
  have hgen := borelDressedSeries_bulk_derivative
    (fun a' : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a').2) • b (ofLex a').1)
    (fun a' => decide (degree (ofLex a').1 % 2 = 1))
    (fun i => b i) (fun i => decide (degree i % 2 = 1)) B cor one honeOdd
    hS1 hS0 hS2 hP hfirst a rfl rfl f hexp d m
  rw [← hFL a m] at hgen
  exact hgen

end HodgeAtoms
