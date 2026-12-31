module

public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
import all HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.linear
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs_unique
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

/-- Dressed series are closed under addition of inputs: the sum of two dressed series is the
dressed series of the sum of the inputs. The two witnesses are identified by the uniqueness
of the geometric fundamental-solution inputs, and the antidiagonal instances agree. -/
theorem masterFourierDressedSeries_add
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
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ)
      (p p' : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → ((Fin N × ℕ) →₀ A))
      (f f' : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ),
      MasterFourierDressedSeries X I g N b degree p f →
      MasterFourierDressedSeries X I g N b degree p' f' →
      MasterFourierDressedSeries X I g N b degree (p + p') (fun d m => f d m + f' d m) := by
  dsimp only
  intro b degree p p' f f' hf hf'
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  unfold MasterFourierDressedSeries at hf hf' ⊢
  dsimp only at hf hf' ⊢
  obtain ⟨ω1, B1, cor1, hgeo1, hexp1⟩ := hf
  obtain ⟨ω2, B2, cor2, hgeo2, hexp2⟩ := hf'
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  have hu := geometricBorelFundamentalSolutionInputs_unique _ (masterTarget_action_coordinates g)
    B1 B2 cor1 cor2 hgeo1 hgeo2
  obtain ⟨rfl, rfl⟩ := hu
  let B1' : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ ≃ₗ[Polynomial ℂ]
      Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) := B1
  let cor1' : effectiveNumericalCurveClasses (W[X.over,I]).hom → ℕ →
      List (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) →
      Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) := cor1
  refine ⟨ω1, B1, cor1, hgeo1, ?_⟩
  intro d m
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI := effectiveCurveAntidiagonal (W[X.over,I]).hom ω1
  have hexp1' : BorelLoopExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ (f d m)
      (fun i => fundamentalSolutionTangentCoefficient B1' (fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1) (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor1' b (fun a => decide (degree a % 2 = 1)) p d m i) :=
    hexp1 d m
  have hexp2W : BorelLoopExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ (f' d m)
      (fun i => @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _
        (Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom)
        _ (effectiveCurveAntidiagonal (W[X.over,I]).hom ω2) _ B1' (fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1) (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor1' b (fun a => decide (degree a % 2 = 1)) p' d m i) :=
    hexp2 d m
  have hexp2' : BorelLoopExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ (f' d m)
      (fun i => fundamentalSolutionTangentCoefficient B1' (fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1) (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor1' b (fun a => decide (degree a % 2 = 1)) p' d m i) := by
    have h := hexp2W
    refine (congrArg₂ (BorelLoopExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ) rfl ?_).mpr h
    funext i
    exact fundamentalSolutionTangentCoefficient_antidiagonal_independent _ _ B1' _ _ cor1' b _ p' d m i
  show BorelLoopExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ (f d m + f' d m)
    (fundamentalSolutionTangentCoefficient B1' (fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1) (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor1' b (fun a => decide (degree a % 2 = 1)) (p + p') d m)
  have h := borelLoopExpansionAtInfinity_add (ComplexPoint W[X.over,I]) ℂ hexp1' hexp2'
  have hcoeff : (fundamentalSolutionTangentCoefficient B1' (fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1) (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor1' b (fun a => decide (degree a % 2 = 1)) (p + p') d m) =
      (fun i => fundamentalSolutionTangentCoefficient B1' (fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1) (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor1' b (fun a => decide (degree a % 2 = 1)) p d m i +
      fundamentalSolutionTangentCoefficient B1' (fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1) (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor1' b (fun a => decide (degree a % 2 = 1)) p' d m i) :=
    funext fun i => fundamentalSolutionTangentCoefficient_add _ _ _ _ _ _ _ _ _ _ _
  rw [hcoeff]
  exact h
/-- Dressed series are stable under complex scalar multiplication of the input. -/
theorem masterFourierDressedSeries_smul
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
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ) (α : ℂ)
      (p : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → ((Fin N × ℕ) →₀ A))
      (f : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ),
      MasterFourierDressedSeries X I g N b degree p f →
      MasterFourierDressedSeries X I g N b degree (α • p) (fun d m => α • f d m) := by
  dsimp only
  intro b degree α p f hf
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  unfold MasterFourierDressedSeries at hf ⊢
  dsimp only at hf ⊢
  obtain ⟨ω1, B1, cor1, hgeo1, hexp1⟩ := hf
  let B1' : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ ≃ₗ[Polynomial ℂ]
      Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) := B1
  let cor1' : effectiveNumericalCurveClasses (W[X.over,I]).hom → ℕ →
      List (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) →
      Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) := cor1
  refine ⟨ω1, B1, cor1, hgeo1, ?_⟩
  intro d m
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI := effectiveCurveAntidiagonal (W[X.over,I]).hom ω1
  have hexp1' : BorelLoopExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ (f d m)
      (fun i => fundamentalSolutionTangentCoefficient B1' (fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1) (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor1' b (fun a => decide (degree a % 2 = 1)) p d m i) :=
    hexp1 d m
  show BorelLoopExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ (α • f d m)
    (fundamentalSolutionTangentCoefficient B1' (fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1) (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor1' b (fun a => decide (degree a % 2 = 1)) (α • p) d m)
  have h := borelLoopExpansionAtInfinity_smul (ComplexPoint W[X.over,I]) ℂ α hexp1'
  have hleft : (α • p) = ((Polynomial.C α) • p) := by
    funext d m
    ext a
    simp [Pi.smul_apply, Finsupp.smul_apply, Polynomial.smul_eq_C_mul, smul_eq_mul]
  have hright : ∀ h : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ,
      α • h = (Polynomial.C α) • h := by
    intro h
    have hC : (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ))
        (Polynomial.C α) = algebraMap ℂ _ α := by
      have hcomm := AlgHom.commutes (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint W[X.over,I]) ℂ)) α
      simpa using hcomm
    rw [Algebra.smul_def]
    show algebraMap ℂ _ α * h =
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)) (Polynomial.C α) * h
    rw [hC]
  have hcoeff : (fundamentalSolutionTangentCoefficient B1' (fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1) (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor1' b (fun a => decide (degree a % 2 = 1)) (α • p) d m) =
      (fun i => α • fundamentalSolutionTangentCoefficient B1' (fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1) (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor1' b (fun a => decide (degree a % 2 = 1)) p d m i) := by
    funext i
    rw [hleft, hright, fundamentalSolutionTangentCoefficient_smul]
  rw [hcoeff]
  exact h
/-- The zero input has the zero dressed series. -/
theorem masterFourierDressedSeries_zero
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : ℕ) (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp) :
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
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ),
      MasterFourierDressedSeries X I g N b degree 0 0 := by
  dsimp only
  intro b degree
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  unfold MasterFourierDressedSeries
  dsimp only
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint (masterEquivariantTarget X I).over) ℂ)).toRingHom
  obtain ⟨-, B, cor, hgeo⟩ := geometricBorelFundamentalSolutionRealization
    (masterEquivariantTarget X I) (masterTarget_action_coordinates g)
  refine ⟨(masterBlowup_left X.over I).symm ▸ ω, B, cor, hgeo, ?_⟩
  intro d m
  letI := effectiveCurveAntidiagonal (W[X.over,I]).hom ((masterBlowup_left X.over I).symm ▸ ω)
  let B' : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ ≃ₗ[Polynomial ℂ]
      Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) := B
  let cor' : effectiveNumericalCurveClasses (W[X.over,I]).hom → ℕ →
      List (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) →
      Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) := cor
  show BorelLoopExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ
    ((0 : effectiveNumericalCurveClasses (W[X.over,I]).hom → ((Fin N ×ₗ ℕ) →₀ ℕ) →
      LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ) d m)
    (fundamentalSolutionTangentCoefficient B' (fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1) (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor' b (fun a => decide (degree a % 2 = 1)) 0 d m)
  have h0 := borelPolynomialExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ
    (0 : BorelLoopCohomologyRing (ComplexPoint W[X.over,I]) ℂ)
  have hv : (0 : effectiveNumericalCurveClasses (W[X.over,I]).hom → ((Fin N ×ₗ ℕ) →₀ ℕ) →
        LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ) d m =
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
        (0 : BorelLoopCohomologyRing (ComplexPoint W[X.over,I]) ℂ) := by
    simp
  have ha : (fundamentalSolutionTangentCoefficient B' (fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1) (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor' b (fun a => decide (degree a % 2 = 1)) 0 d m) =
      (fun i => if 0 ≤ i then (0 : BorelLoopCohomologyRing (ComplexPoint W[X.over,I]) ℂ).coeff i.toNat else 0) := by
    funext i
    by_cases hodd : ∀ j, decide (degree (ofLex j).1 % 2 = 1) = true → m j ≤ 1
    · rw [fundamentalSolutionTangentCoefficient_eq_sum _ _ _ _ _ _ 0 d m i hodd]
      split_ifs <;> simp [fundamentalSolutionPolynomialCoefficient]
    · rw [fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree _ _ _ _ _ _ 0 d m i hodd]
      split_ifs <;> simp
  refine (congrArg₂ (BorelLoopExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ) hv ha).mpr h0

end HodgeAtoms
