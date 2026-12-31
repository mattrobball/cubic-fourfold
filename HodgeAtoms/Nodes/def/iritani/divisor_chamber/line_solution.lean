module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_convergent
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.cone_family_substitution
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.result
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_del
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.input
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch
public import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_bridge
public import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_expansion
public import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_finite
public import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_substitution
import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_data_facts
import HodgeAtoms.Nodes.«def».iritani.center_substitution.input_bounds
import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.graded_recovery
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_nonneg.correlator
import Mathlib.Tactic
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_basis_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.stable_map_cycle_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.degree_rational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.extend_homogeneous_basis
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.basis
public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical LaurentPolynomial TensorProduct DirectSum
namespace HodgeAtoms
open QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
variable (Y : SmoothProjectiveComplexVariety)
local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
variable (W : SmoothProjectiveComplexVariety)
local notation "DW" => effectiveNumericalCurveClasses W.over.hom
local notation "FY" => ComplexPoint Y.over
local notation "FW" => ComplexPoint W.over
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
  (oneCyclePairing)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
  (oneCycleGroup)
set_option quotPrecheck false
local notation "ZG" => oneCycleGroup Y.over.left ⧸
  (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)
local notation "DY" => effectiveNumericalCurveClasses Y.structureMap

/-- Ordinary Fourier solution for the signed normal line at a fixed divisor,
given the curve coordinates and the partial fractions of the restriction. -/
theorem lineDivisorTransform_solution [MulAction ℂˣ FW] [ContinuousSMul ℂˣ FW]
    [T2Space (ComplexPoint Y.over)] [SecondCountableTopology (ComplexPoint Y.over)]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    (i : Y.over ⟶ W.over) [IsClosedImmersion i.left]
    {Lam BW : Type} [AddCommGroup Lam] [LinearOrder BW] [Nonempty BW]
    (A : InvertibleSheaf W.over.left) (hA : IsAmple W.over.left A)
    (pos : BW → ℕ) (hpos : ∀ n, {j | pos j ≤ n}.Finite)
    (Eff : AddSubmonoid Lam) (rk : Lam →+ ℤ) (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    (hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite)
    (coord : DW →+ Lam) (hcoordEff : ∀ d, coord d ∈ Eff) (hcoordInj : ∀ d, coord d = 0 → d = 0)
    (hfib : ∀ l, {d | coord d = l}.Finite)
    (degLam : Lam →+ ℤ) (hdegLam : ∀ l, Even (degLam l)) (θW : BW → ℤ)
    (hcoord : Function.Injective coord)
    (a : ℤ) (ha : a = -1 ∨ a = 1) (ha0 : 0 ∉ ({a} : Finset ℤ))
    (line : InvertibleSheaf Y.scheme)
    (V : ({a} : Finset ℤ) → FiniteLocallyFreeSheaf Y.scheme)
    (hV : ∀ i, Nonempty ((V i).obj ≅ ((InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj line).obj))
    (E : Subalgebra.center ℂ HC)
    (heuler : gradedBundleEquivariantEulerClass Y {a} V =
      (a : LaurentPolynomial HC) * LaurentPolynomial.T 1 - LaurentPolynomial.C E.val)
    (hclass : -E.val = DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
      (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) 2
        ((integralCoefficientMap (TopCat.of (ComplexPoint Y.over)) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
            (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.over.left)
              (FiniteLocallyFreeSheaf.det (V ⟨a, Finset.mem_singleton_self a⟩)))))))
    (push : ZG →+ Lam)
    (hemb : ∀ d : DY, coord (numericalInclusionPushforward i.left (Over.w i) d) = push d.val)
    (hp0 : ∀ d : DY, push d.val = 0 → d = 0)
    (hpfin : ∀ l, {d : DY | push d.val = l}.Finite)
    (s : Lam) (hs : degLam s = 2)
    (channel : Lam →+ ℤ) (hsplit : channel s = 1) (hflat : ∀ l ∈ Eff, channel l = 0)
    (C : AddSubmonoid Lam)
    (bound : ℤ) (hb : 2 ≤ bound) (a₀ : BW) (ha₀ : θW a₀ ≤ bound)
    (f : DW → (BW →₀ ℕ) → LocalizedBorelLoopCohomology FW ℂ)
    (hf0 : f 0 0 = 1)
    (hodd : ∀ d m, (∃ b, Odd (θW b) ∧ 1 < m b) → f d m = 0)
    (hmem : ∀ d m, f d m ∈ localizedBorelLoopDegree FW ℂ
        (-degLam (coord d) - m.sum (fun b n => (n : ℤ) * θW b)))
    (hall : ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ HC)
      (deg : ν → ℕ), (∀ j, φ j ∈ DirectSum.summand ℂ (cohomologyPart Y) (deg j)) →
        RestrictsToInverseEulerTwistedCone W Y i ha0 V A θW pos φ deg
          (fun d m => localizedZ FW * f d m))
    (series : DW → (BW →₀ ℕ) → LaurentSeries (LaurentPolynomial HC))
    (P : DW → (BW →₀ ℕ) → Polynomial (LaurentPolynomial HC))
    (B : DW → (BW →₀ ℕ) → ℕ+ →₀ LaurentPolynomial HC)
    (hpf : ∀ d m n, (divisorTransformPartialFractionExpansion (LaurentPolynomial.C E.val)
        (P d m) (B d m)).coeff n = ((a : ℂ) ^ n) • (series d m).coeff n)
    (out : Lam → (BW →₀ ℕ) → LaurentPolynomial HC)
    (hmode : ∀ d m (k : ℤ), out (coord d + k • s) m =
      (divisorTransform (LaurentPolynomial.C E.val)
        (divisorTransformPartialFractionExpansion (LaurentPolynomial.C E.val) (P d m) (B d m))).coeff (-k))
    (hoff : ∀ l, (¬∃ d : DW × ℤ, coord d.1 + d.2 • s = l) → ∀ m, out l m = 0)
    (hsupp : ∀ l, l ∉ C → ∀ m, out l m = 0) :
    let rd := degreeOnNumericalQuotient Y.over.hom
      (FiniteLocallyFreeSheaf.det (V ⟨a, Finset.mem_singleton_self a⟩))
    letI : MulAction ℂˣ FY := Action.instMulAction (Action.trivial (V := Type) ℂˣ FY)
    letI : ContinuousSMul ℂˣ FY := trivialTorusAction_continuousSMul FY
    ∀ (hi : ∀ (t : ℂˣ) (q : FY), Point.continuousMap i (t • q) = t • Point.continuousMap i q),
    (∀ d m, CenterInverseLambdaExpansion FY
      (localizedBorelPullback (Point.continuousMap i) hi (f d m)) (series d m)) →
    (∀ d : DY, degLam (push d.val) - 2 * rd d.val = 2 * numericalTangentFirstChernDegree
      (k := Complex) (X := Y.over.left) (TopologicalSpace.dim Y.over.left) d) →
    (∀ d : DY, push d.val - rd d.val • s ∈ C) →
    (∀ d : DY, degLam (push d.val) - 2 * rd d.val ≤ bound * rk (push d.val)) →
    ∃ Q : FourierChartFactors (ComplexPoint Y.over) Lam BW C degLam θW,
      Q.primary 0 0 = 0 ∧ Q.regular 0 0 = 1 ∧ Q.primary s 0 = 0 ∧
      OrdinaryFourierSolutionValue Y θW (fun d => push d.val - rd d.val • s)
        (fun _ => 1) Q.primary Q.regular (fun l m z => (out l m).coeff z) := by
  classical
  letI : MulAction ℂˣ FY := Action.instMulAction (Action.trivial (V := Type) ℂˣ FY)
  letI : ContinuousSMul ℂˣ FY := trivialTorusAction_continuousSMul FY
  intro rd hi he hc1 hEx hbound
  obtain ⟨r, φ, degree, u, hone, hu, hφ⟩ := exists_homogeneousBasis_with_one Y
  letI : NeZero r := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt u.isLt)⟩
  let pull := localizedBorelPullback (R := ℂ) (Point.continuousMap i) hi
  obtain ⟨hrepr, hunit, ha00, hdeg, hseries⟩ := lineExpansion_data FY
    (fun d => degLam (coord d)) (fun d => hdegLam _) θW degree φ hφ
    (fun d m => pull (f d m)) series (by rw [hf0, map_one])
    (fun d m h => by rw [hodd d m h, map_zero])
    (fun d m => localizedBorelPullback_mem_degree _ hi _ (f d m) (hmem d m)) he
  obtain ⟨RK, hRK, hRKfin⟩ := exists_effective_integral_rank Y
  let detN := FiniteLocallyFreeSheaf.det (V ⟨a, Finset.mem_singleton_self a⟩)
  let ρd (d : DY) := degreeOnNumericalQuotient Y.over.hom detN d.val
  let ρ_Z := algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.over.left) detN
  let ρ_Q : (TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    (integralCoefficientMap (TopCat.of (ComplexPoint Y.over)) 2).hom
      ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom ρ_Z)
  have hδ : ∀ d : DY, ∀ β ∈ representedStableMapHomologyClasses Y.over d,
      ((TopCat.of (ComplexPoint Y.over)).singularKronecker
        (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 2 ρ_Q).hom
          ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
            (TopCat.of (ComplexPoint Y.over)) 2
            (HodgeAtoms.IntegralKronecker.homologyComparison
              (TopCat.of (ComplexPoint Y.over)) 2 β)) = (ρd d : ℚ) := by
    intro d β hβ
    have : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
    have : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    have : LocallyOfFiniteType (CategoryTheory.Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
    obtain ⟨n, F, hF⟩ := hβ
    have hcl := numericalPairingStableMapCycleClass Y.over (TopologicalSpace.dim Y.over.left) F
    have hnd := numericalPairingDegreeRational Y.over (TopologicalSpace.dim Y.over.left) detN
      (markedMapPointImageCycle Y.over.hom F.toStableMap.obj)
    dsimp only at hnd
    rw [hcl] at hnd
    have hkron := mixedKroneckerPairing_rat_apply (TopCat.of (ComplexPoint Y.over)) 2
      ρ_Q
      ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
        (TopCat.of (ComplexPoint Y.over)) 2
        (HodgeAtoms.IntegralKronecker.homologyComparison
          (TopCat.of (ComplexPoint Y.over)) 2 β))
    rw [← hkron]
    have hρQ_eq : ρ_Q = (integralCoefficientMap (TopCat.of (ComplexPoint Y.over)) 2).hom
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
          (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.over.left) detN)) := by
      rfl
    rw [hρQ_eq, hnd]
    unfold ρd
    have hmk := degreeOnNumericalQuotient_mk Y.over.hom detN
      (markedMapPointImageCycle Y.over.hom F.toStableMap.obj)
    have h3 : QuotientAddGroup.mk'
        (⨅ B : InvertibleSheaf Y.scheme, (oneCyclePairing Y.over.hom B).ker)
        (markedMapPointImageCycle Y.over.hom F.toStableMap.obj) = d.1 := hF
    rw [h3] at hmk
    rw [← hmk]
  refine lineSubstitution_finite Y Eff rk hrk hEffTop coord hcoordEff hcoordInj hfib
    degLam hdegLam θW degree DY RK hRK hRKfin push rd ?_ ?_ ?_ (AddSubmonoid.subtype DY)
    Subtype.val_injective (fun y => ⟨fun h => ⟨⟨y, h⟩, rfl⟩, by rintro ⟨d,rfl⟩; exact d.property⟩)
    hc1 s hs channel hsplit hflat C hEx bound hb hbound a₀ ha₀ a ha ha0 V ρ_Q hδ
    E.val φ series ha00 (centerDescendantInputCoefficient_bounded φ series)
    (centerDescendantInputCoefficient_finite φ series) hdeg hseries hcoord P B hpf out
    hmode hoff hsupp _ rfl ?_ ?_
  · intro y hy
    rw [← show _ = push y from hemb ⟨y,hy⟩]
    exact hcoordEff _
  · intro y hy h
    exact congrArg Subtype.val (hp0 ⟨y,hy⟩ h)
  · intro l
    exact ((hpfin l).image (fun d : DY => d.val)).subset fun y h => ⟨⟨y,h.1⟩,h.2,rfl⟩
  · have hm : ∀ j, φ j ∈ DirectSum.summand ℂ (cohomologyPart Y) (degree j) := by
      intro j
      obtain ⟨c,hc⟩ := hφ j
      rw [hc]
      exact DirectSum.of_mem_summand _ _
    have H := lineExpansion_bridge Y W i A hA θW pos hpos Eff coord hcoordEff hfib hcoordInj
      (fun l => (hpfin l).subset fun d hd => (hemb d).symm.trans hd) ha0 V φ degree hunit
      series (fun d => degLam (coord d)) (fun _ => hdegLam _) hrepr f (hall φ degree hm) hi he
    intro hEff α v hα hα0 hv
    apply H hEff α v hα hα0
    intro d x
    rw [hemb]
    exact hv d x
  · choose cls hcls using hφ
    let _ : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
    let _ : IsGrothendieckProjective (Y.scheme ↘ Spec (.of ℂ)) :=
      smoothProjectiveComplexVariety_isGrothendieckProjective Y
    obtain ⟨L,hL⟩ := projectiveHasAmpleInvertibleSheaf ℂ Y.scheme
    have H := lineDivisor_finite Y a ha ha0 line V hV E heuler hclass φ degree cls hcls u hu hone L hL
    have hcor : eulerNormalizationTwistedCorrelator Y ha0 V =
        fun n β x p => (inverseEulerTwistedCorrelator Y {a} ha0 V n p).2 β x := by
      funext n β x p
      exact (inverseEulerTwistedCorrelator_eq_qrr Y {a} ha0 V n β x p).symm
    simp only [hcor, bundleFirstChernDegree_apply] at H ⊢
    exact H

end HodgeAtoms
