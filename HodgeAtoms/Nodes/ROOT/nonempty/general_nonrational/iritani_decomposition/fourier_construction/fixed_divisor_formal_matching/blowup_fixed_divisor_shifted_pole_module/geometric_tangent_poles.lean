module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_tangent_coefficient
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback
import HodgeAtoms.Nodes.change.geometric_borel_tangent_coefficient.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.blowup_fixed_divisor_shifted_pole_module.tangent_poles

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Contact relations for geometric last-mark integrals imply partial fractions
for the restriction of any geometric tangent coefficient to a fixed space. -/
theorem geometricTangent_partialFractions_of_contact_relation
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (E : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (hc : ∀ x, Commute E x)
    (h : let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
         let Δ := effectiveNumericalCurveClasses Y.structureMap
         letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
           (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
         ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
           (cor : Δ → ℕ → List H → Module.Dual (Polynomial ℂ) H),
           GeometricBorelFundamentalSolutionInputs Y B cor →
           ∀ s : Finset (Δ × ℕ), ∃ (l : List ℕ+) (e : ℕ), l.Nodup ∧
           ∀ d' (xs : List H), (d', xs.length) ∈ s → ∀ (q : ℕ) (b : H),
           ((l.map (fun k => Polynomial.C E + k.val • Polynomial.X)).prod * Polynomial.X ^ e).sum
             (fun j c => cor d' (q + j) xs (E * c * b)) = 0)
    (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (den : ℕ+ → LocalizedBorelLoopCohomology F ℂ) (D : OrdinaryCohomologyRing F ℂ)
      (f : C(F, ComplexPoint Y.over)) (hf : ∀ (t : ℂˣ) (x : F), f (t • x) = t • f x),
      borelCohomologyRingPullback (R := ℂ) f hf E =
        borelLambda F ℂ - ordinaryToBorelCohomology F (fun _ _ => rfl) D →
      (∀ a, a * D = D * a) → (∀ k, IsUnit (den k)) →
      (∀ k, den k = localizedLambda F -
        fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.C D) +
        (k.val : ℂ) • localizedZ F) →
      ∀ d v, GeometricBorelTangentCoefficient Y d v →
        FixedDivisorBorelPartialFractions F den (localizedBorelPullback (R := ℂ) f hf v) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro den D f hf hφ hD hu hd d v hv
  let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  obtain ⟨ω, N, basis, degree, B, cor, _, _, hgeo, p, m, hexp⟩ :=
    (geometricBorelTangentCoefficient_iff Y d v).mp hv
  let := effectiveCurveAntidiagonal Y.structureMap ω
  let odd (i : Fin N) := decide (degree i % 2 = 1)
  let bulk (j : Fin N ×ₗ ℕ) := ((Polynomial.X : Polynomial ℂ) ^ (ofLex j).2) • basis (ofLex j).1
  let bulkOdd (j : Fin N ×ₗ ℕ) := odd (ofLex j).1
  have hp := borelLoopExpansionAtInfinity_pullback F (fun _ _ => rfl) f hf v _ hexp
  exact tangent_partialFractions_of_contact_relation B bulk bulkOdd cor basis odd p d m
    (pairing_frobenius Y B cor hgeo) E hc (h B cor hgeo) F den D
    (borelCohomologyRingPullback (R := ℂ) f hf).toRingHom hφ hD hu hd _ hp

end HodgeAtoms
