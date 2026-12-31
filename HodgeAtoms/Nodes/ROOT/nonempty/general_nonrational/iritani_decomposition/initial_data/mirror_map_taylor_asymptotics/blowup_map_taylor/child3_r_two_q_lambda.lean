module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.linear
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs_unique
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

/-- Multiplication by the equivariant parameter `λ` multiplies the expansion at infinity of a
localized Borel loop termwise by `λ`. -/
theorem borelLoopExpansionAtInfinity_lambda_mul (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (R : Type) [CommRing R]
    {v : LocalizedBorelLoopCohomology Y R} {a : ℤ → BorelCohomologyRing Y R}
    (h : BorelLoopExpansionAtInfinity Y R v a) :
    BorelLoopExpansionAtInfinity Y R
      ((algebraMap (MvPolynomial Bool R) (LocalizedBorelLoopCohomology Y R)
        (MvPolynomial.X true)) * v) (fun i => borelLambda Y R * a i) := by
  obtain ⟨⟨N, hN⟩, s, p, hinj, hv, hconv⟩ := (borelLoopExpansionAtInfinity_iff Y R v a).mp h
  have hX : algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R) (MvPolynomial.X true) =
      Polynomial.C (borelLambda Y R) :=
    borelLoopParamCenterHom_X_true Y _
  refine (borelLoopExpansionAtInfinity_iff Y R _ _).mpr
    ⟨⟨N, fun i hi => by rw [hN i hi, mul_zero]⟩, s, Polynomial.C (borelLambda Y R) * p, hinj,
      ?_, ?_⟩
  · rw [hv, ← Algebra.smul_def, TensorProduct.smul_tmul', TensorProduct.smul_tmul,
      Algebra.smul_def, hX]
  · intro i
    have hsum : ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).sum
          (fun j c => c * (borelLambda Y R * a (i - j))) =
        borelLambda Y R * ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).sum
          (fun j c => c * a (i - j)) := by
      unfold Polynomial.sum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      exact (mul_assoc _ _ _).symm.trans
        ((congrArg (· * a (i - j)) (borelLambda_comm Y R _).symm).trans (mul_assoc _ _ _))
    rw [hsum, hconv i]
    by_cases hi : 0 ≤ i <;> simp [hi]

/-- Two dressed series whose inputs differ by the factor `λ` differ by the factor `λ`. -/
theorem masterFourierDressedSeries_X_smul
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
      (p : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → ((Fin N × ℕ) →₀ A))
      (f f' : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ),
      MasterFourierDressedSeries X I g N b degree p f →
      MasterFourierDressedSeries X I g N b degree ((Polynomial.X : A) • p) f' →
      ∀ d m, f' d m = algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ)
        (MvPolynomial.X true) * f d m := by
  dsimp only
  intro b degree p f f' hf hf' d m
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  obtain ⟨ω1, B1, cor1, hgeo1, hexp1⟩ :=
    masterFourierDressedSeries_exists X I g N b degree p f hf
  obtain ⟨ω2, B2, cor2, hgeo2, hexp2⟩ :=
    masterFourierDressedSeries_exists X I g N b degree _ f' hf'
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
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI := effectiveCurveAntidiagonal (W[X.over,I]).hom ω1
  have hexp1' : BorelLoopExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ (f d m)
      (fun i => fundamentalSolutionTangentCoefficient B1' (fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1) (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor1' b (fun a => decide (degree a % 2 = 1)) p d m i) :=
    hexp1 d m
  have hexp2W : BorelLoopExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ (f' d m)
      (fun i => @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _
        (Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom)
        _ (effectiveCurveAntidiagonal (W[X.over,I]).hom ω2) _ B1' (fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1) (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor1' b (fun a => decide (degree a % 2 = 1)) ((Polynomial.X : Polynomial ℂ) • p) d m i) :=
    hexp2 d m
  have hexp2' : BorelLoopExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ (f' d m)
      (fun i => fundamentalSolutionTangentCoefficient B1' (fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1) (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor1' b (fun a => decide (degree a % 2 = 1)) ((Polynomial.X : Polynomial ℂ) • p) d m i) := by
    have h := hexp2W
    refine (congrArg₂ (BorelLoopExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ) rfl ?_).mpr h
    funext i
    exact fundamentalSolutionTangentCoefficient_antidiagonal_independent _ _ B1' _ _ cor1' b _ _ d m i
  have h := borelLoopExpansionAtInfinity_lambda_mul (ComplexPoint W[X.over,I]) ℂ hexp1'
  have hX : ∀ y : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ,
      (Polynomial.X : Polynomial ℂ) • y = borelLambda (ComplexPoint W[X.over,I]) ℂ * y := by
    intro y
    show (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ))
      (Polynomial.X : Polynomial ℂ) * y = _
    rw [Polynomial.aeval_X]
  have hcoeff : (fun i => fundamentalSolutionTangentCoefficient B1' (fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1) (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor1' b (fun a => decide (degree a % 2 = 1)) ((Polynomial.X : Polynomial ℂ) • p) d m i) =
      (fun i => borelLambda (ComplexPoint W[X.over,I]) ℂ * fundamentalSolutionTangentCoefficient B1' (fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1) (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor1' b (fun a => decide (degree a % 2 = 1)) p d m i) := by
    funext i
    rw [fundamentalSolutionTangentCoefficient_smul, hX]
  rw [hcoeff] at hexp2'
  exact borelLoopExpansionAtInfinity_eq_of_same (ComplexPoint W[X.over,I]) ℂ hexp2' h

end HodgeAtoms
