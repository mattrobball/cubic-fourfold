module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_convergent
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.cone_family_substitution
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.restricted_series_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricts_to_twisted_cone.api
import Mathlib.Tactic
public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical LaurentPolynomial TensorProduct DirectSum
namespace HodgeAtoms
open QRR
variable (Y : SmoothProjectiveComplexVariety)
local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
variable (W : SmoothProjectiveComplexVariety)
local notation "DW" => effectiveNumericalCurveClasses W.over.hom
local notation "FY" => ComplexPoint Y.over
local notation "FW" => ComplexPoint W.over

/-- Substitution on a fixed divisor agrees with taking the Laurent coefficients of
the restriction, shifted by the loop parameter in the cone convention. -/
theorem lineExpansion_bridge [MulAction ℂˣ FW] [ContinuousSMul ℂˣ FW]
    (i : Y.over ⟶ W.over) [IsClosedImmersion i.left]
    {Lam BW I : Type} [AddCommGroup Lam] [LinearOrder BW] [Fintype I] [LinearOrder I]
    (A : InvertibleSheaf W.over.left) (hA : IsAmple W.over.left A)
    (θW : BW → ℤ) (pos : BW → ℕ) (hpos : ∀ n, {j | pos j ≤ n}.Finite)
    (Eff : AddSubmonoid Lam)
    (coord : DW →+ Lam) (hcoord : ∀ d, coord d ∈ Eff)
    (hfib : ∀ l, {d | coord d = l}.Finite) (hcoord0 : ∀ d, coord d = 0 → d = 0)
    (hemb : ∀ l, {d | coord (numericalInclusionPushforward i.left (Over.w i) d) = l}.Finite)
    {S : Finset ℤ} (hW : 0 ∉ S) (V : S → FiniteLocallyFreeSheaf Y.scheme)
    (φ : Module.Basis I ℂ HC) (degree : I → ℕ)
    (hunit : ∀ j, φ.repr 1 j ≠ 0 → Even (degree j))
    (series : DW → (BW →₀ ℕ) → LaurentSeries (LaurentPolynomial HC))
    (D : DW → ℤ) (hD : ∀ d, Even (D d))
    (hrepr : ∀ d m c k j, φ.repr (((series d m).coeff c).coeff k) j ≠ 0 →
      (degree j : ℤ) + 2 * k - 2 * c = -D d - m.sum fun j n => (n : ℤ) * θW j)
    (f : DW → (BW →₀ ℕ) → LocalizedBorelLoopCohomology FW ℂ)
    (hcone : RestrictsToInverseEulerTwistedCone W Y i hW V A θW pos φ degree
      (fun d m => localizedZ FW * f d m)) :
    letI : MulAction ℂˣ FY := Action.instMulAction (Action.trivial (V := Type) ℂˣ FY)
    letI : ContinuousSMul ℂˣ FY := trivialTorusAction_continuousSMul FY
    ∀ (hi : ∀ (t : ℂˣ) (q : FY), Point.continuousMap i (t • q) = t • Point.continuousMap i q),
    (∀ d m, CenterInverseLambdaExpansion FY
      (localizedBorelPullback (Point.continuousMap i) hi (f d m)) (series d m)) →
    ∀ (hEff : ∀ x ∈ effMonomialCone (BW := BW) Eff,
        {fs : List (Lam × (BW →₀ ℕ)) |
          (∀ y ∈ fs, y ∈ effMonomialCone (BW := BW) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
      (α : I ×ₗ (ℕ ×ₗ ℤ) → TwistSeries (familyTwist θW (effMonomialCone Eff) hEff))
      (u : effectiveNumericalCurveClasses Y.structureMap →
        TwistSeries (familyTwist θW (effMonomialCone Eff) hEff)),
      (∀ b s, (α b).coeff s = if s ∈ (familyTwist θW (effMonomialCone Eff) hEff).K ∧
          (familyTwist θW (effMonomialCone Eff) hEff).good s then
        ∑ d ∈ (hfib s.1).toFinset, centerDescendantInputCoefficient φ series (ofLex b).1
          (ofLex (ofLex b).2).1 (ofLex (ofLex b).2).2 d s.2 else 0) →
      (∀ b, (α b).coeff 0 = 0) →
      (∀ d s, (u d).coeff s = if s = (coord (numericalInclusionPushforward i.left (Over.w i) d), 0) then 1 else 0) →
      ∀ s, (s ∈ (familyTwist θW (effMonomialCone Eff) hEff).K ∧
          (familyTwist θW (effMonomialCone Eff) hEff).good s) → ∀ p a : ℤ,
        ∑ d ∈ (hfib s.1).toFinset, ((series d s.2).coeff (-a)).coeff (p - 1) =
          ∑ᶠ x : effectiveNumericalCurveClasses Y.structureMap × ((I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ),
            (u x.1 * superMonomial α x.2).coeff s • (twistedBigJCoefficient φ degree (dualVectors Y φ)
              (gradedBundleEquivariantEulerClass Y S V)
              (eulerNormalizationTwistedCorrelator Y hW V) x.1 x.2 p).coeff a := by
  classical
  letI : MulAction ℂˣ FY := Action.instMulAction (Action.trivial (V := Type) ℂˣ FY)
  letI : ContinuousSMul ℂˣ FY := trivialTorusAction_continuousSMul FY
  intro hi he hEff α u hα hα0 hu s hs p a
  obtain ⟨hi', e', F, he', hF, hpt⟩ :=
    (restrictsToInverseEulerTwistedCone_iff W Y _ _ _ _ _ _ _ _ _).mp hcone
  have hshift : ∀ d m k p, ((e' d m).coeff k).coeff p = ((series d m).coeff k).coeff (p - 1) := by
    intro d m k p
    have hx := he' d m
    try dsimp only at hx
    rw [map_mul, localizedBorelPullback_localizedZ (Point.continuousMap i) hi'] at hx
    have hz : fixedDivisorBorelLaurentEvaluation FY (LaurentPolynomial.T 1) = localizedZ FY := by
      have h := (fixedDivisorBorelLaurentEvaluation_spec FY).2.2 1
      rw [Nat.cast_one, pow_one] at h
      exact h.trans (localizedZ_def FY).symm
    have hy := centerInverseLambdaExpansion_laurent_mul FY (LaurentPolynomial.T 1)
      _ (series d m) (HahnSeries.single 0 (LaurentPolynomial.T 1) * series d m)
      (fun n => HahnSeries.coeff_single_zero_mul) (he d m)
    rw [hz] at hy
    rw [centerInverseLambdaExpansion_unique FY _ _ _ hx hy]
    exact (congrArg (fun M => M.coeff p)
      (HahnSeries.coeff_single_zero_mul (r := LaurentPolynomial.T 1) (x := series d m) (a := k))).trans
      (laurent_T_one_mul_coeff ((series d m).coeff k) p)
  have hmain := twistedConePoint_coeff_eq_substitution W Y hW V V
    (fun _ => ⟨Iso.refl _⟩) A hA θW pos hpos Eff hEff coord hcoord hfib hcoord0
    (numericalInclusionPushforward i.left (Over.w i)) hemb φ degree hunit e' D hD
    (fun d m c k j h => hrepr d m c (k - 1) j (by rwa [hshift] at h)) F hF hpt α ?_ hα0 u
    (fun d s => by convert hu d s) s hs p a
  rotate_left
  · intro i k c s
    rw [hα]
    refine if_congr Iff.rfl (Finset.sum_congr rfl fun d _ => ?_) rfl
    refine (centerDescendantInputCoefficient_apply φ series i k c d s.2).trans ?_
    refine congrArg (fun y : QRR.CohomologyRing Y => φ.repr y i)
      (congrArg₂ (· - ·) (hshift d s.2 (-c) k).symm ?_)
    split_ifs <;> first | rfl | (exfalso; tauto)
  refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) hmain
  exact (hshift d s.2 (-a) p).symm

end HodgeAtoms
