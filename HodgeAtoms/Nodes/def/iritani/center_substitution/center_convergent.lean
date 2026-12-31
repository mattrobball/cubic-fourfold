module

public import HodgeAtoms.Nodes.«def».iritani.center_descendant_input_coefficient
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_convergent_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
public import Mathlib.RingTheory.LaurentSeries
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.marked_value_linear
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge_sum
import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_push
import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum

namespace HodgeAtoms


variable (Y : SmoothProjectiveComplexVariety)

local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
local notation "toC" => DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))

/-- The factors of the center transform, from the twisted factors of the center and the expression of the
restricted J-function as a substitution in the twisted big J-function. All data on curve classes are
abstract. -/
theorem exists_center_convergentValue
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {Lam ZG DW BW I : Type} [AddCommGroup Lam] [AddCommGroup ZG] [AddCommMonoid DW]
    [LinearOrder BW] [Nonempty BW] [Fintype I] [LinearOrder I] [Nonempty I]
    -- the lattice and the curve classes of the ambient space
    (Eff : AddSubmonoid Lam) (rk : Lam →+ ℤ) (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    (hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite)
    (coord : DW →+ Lam) (hcoordEff : ∀ d, coord d ∈ Eff) (hcoordInj : ∀ d, coord d = 0 → d = 0)
    (hfib : ∀ l, {d | coord d = l}.Finite)
    (degLam : Lam →+ ℤ) (hdegLam : ∀ l, Even (degLam l)) (θW : BW → ℤ) (degree : I → ℕ)
    -- the curve classes of the center
    (DZc : AddSubmonoid ZG) (RK : ZG →+ ℤ) (hDZrk : ∀ y ∈ DZc, y ≠ 0 → 0 < RK y)
    (hDZTop : ∀ n : ℤ, {y ∈ DZc | RK y ≤ n}.Finite)
    (push : ZG →+ Lam) (rd : ZG →+ ℤ) (hpushEff : ∀ y ∈ DZc, push y ∈ Eff)
    (hpushInj : ∀ y ∈ DZc, push y = 0 → y = 0) (hpushFin : ∀ l, {y ∈ DZc | push y = l}.Finite)
    (e : effectiveNumericalCurveClasses Y.structureMap →+ ZG) (he : Function.Injective e)
    (hrange : ∀ y, y ∈ DZc ↔ ∃ d, e d = y)
    (hc1 : ∀ d, degLam (push (e d)) - 2 * rd (e d) = 2 * numericalTangentFirstChernDegree
      (k := Complex) (X := Y.over.left) (TopologicalSpace.dim Y.over.left) d)
    -- the restricted J-function
    (φ : Module.Basis I ℂ HC) (series : DW → (BW →₀ ℕ) → LaurentSeries (LaurentPolynomial HC))
    (ha00 : ∀ i n k, centerDescendantInputCoefficient φ series i n k 0 0 = 0)
    (hk : ∀ d m, ∃ c : ℕ, ∀ b : I ×ₗ (ℕ ×ₗ ℤ), centerDescendantInputCoefficient φ series
      (ofLex b).1 (ofLex (ofLex b).2).1 (ofLex (ofLex b).2).2 d m ≠ 0 →
        (ofLex (ofLex b).2).2 ≤ (c : ℤ))
    (hkfin : ∀ d m (t : ℤ), {b : I ×ₗ (ℕ ×ₗ ℤ) | (ofLex (ofLex b).2).2 = t ∧
      centerDescendantInputCoefficient φ series (ofLex b).1 (ofLex (ofLex b).2).1
        (ofLex (ofLex b).2).2 d m ≠ 0}.Finite)
    (hdeg : ∀ (b : I ×ₗ (ℕ ×ₗ ℤ)) d m, centerDescendantInputCoefficient φ series
      (ofLex b).1 (ofLex (ofLex b).2).1 (ofLex (ofLex b).2).2 d m ≠ 0 →
        (2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ)) -
            2 * (ofLex (ofLex b).2).2 =
          degLam (coord d) + m.sum (fun j n => (n : ℤ) * θW j) ∧
        (Odd (degree (ofLex b).1 : ℤ) ↔ Odd (m.sum fun j n => (n : ℤ) * θW j)))
    (hseries : ∀ d m, (∃ j, Odd (θW j) ∧ 1 < m j) → series d m = 0)
    -- the twisted big J-function
    (J : effectiveNumericalCurveClasses Y.structureMap → ((I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) → ℤ →
      LaurentPolynomial HC)
    (hJodd : ∀ d m, (∃ b, Odd (degree (ofLex b).1 : ℤ) ∧ 1 < m b) → ∀ p, J d m p = 0)
    (hJorder : ∀ d, ∃ c : ℤ, ∀ m p k, (J d m p).coeff k ≠ 0 →
      k ≤ m.sum (fun b n => (n : ℤ) * (ofLex (ofLex b).2).2) + c)
    (hbridge : ∀ (hEff : ∀ x ∈ effMonomialCone (BW := BW) Eff,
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
      (∀ d s, (u d).coeff s = if s = (push (e d), 0) then 1 else 0) →
      ∀ s, (s ∈ (familyTwist θW (effMonomialCone Eff) hEff).K ∧
          (familyTwist θW (effMonomialCone Eff) hEff).good s) → ∀ p a : ℤ,
        ∑ d ∈ (hfib s.1).toFinset, ((series d s.2).coeff (-a)).coeff (p - 1) =
          ∑ᶠ x : effectiveNumericalCurveClasses Y.structureMap × ((I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ),
            (u x.1 * superMonomial α x.2).coeff s • (J x.1 x.2 p).coeff a)
    -- the divisor class and the Gaussian
    (ρ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2))
    (hδ : ∀ d, ∀ β ∈ representedStableMapHomologyClasses Y.over d,
      ((TopCat.of (ComplexPoint Y.over)).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ 2 ρ).hom
          ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
            (TopCat.of (ComplexPoint Y.over)) 2
            (HodgeAtoms.IntegralKronecker.homologyComparison
              (TopCat.of (ComplexPoint Y.over)) 2 β)) = (rd (e d) : ℚ))
    (c : ℂ) (h : HC) (hh : h = c • (toC (DirectSum.of _ 2 ρ) : HC)) (hnil : IsNilpotent h)
    (s : ℂ) (hs : s ≠ 0)
    (G : LaurentSeries (LaurentPolynomial HC) →ₗ[ℂ] LaurentSeries (LaurentPolynomial HC))
    (hG : ∀ (f : LaurentSeries (LaurentPolynomial HC)) (n : ℤ), (∀ k < n, f.coeff k = 0) →
      ∀ k < n, (G f).coeff k = 0)
    -- the twisted factors of the center
    (input : effectiveNumericalCurveClasses Y.structureMap → ((I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) →
      LaurentSeries (LaurentPolynomial HC))
    (hinput : ∀ d m k p, ((input d m).coeff (-k)).coeff p = (J d m (p + 1)).coeff k)
    (τ : effectiveNumericalCurveClasses Y.structureMap × ℤ → ((I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) → HC)
    (v : effectiveNumericalCurveClasses Y.structureMap × ℤ → ((I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) →
      Polynomial HC)
    (hv0 : v 0 0 = Polynomial.C (s • (1 : HC)))
    (hsupp : ∀ x m, x.2 < 0 ∨ (∃ b, Odd (degree (ofLex b).1 : ℤ) ∧ 1 < m b) →
      τ x m = 0 ∧ v x m = 0)
    (hτdeg : ∀ x m (n : ℕ), (n : ℤ) + (2 * numericalTangentFirstChernDegree
        (k := Complex) (X := Y.over.left) (TopologicalSpace.dim Y.over.left) x.1 - 2 * x.2 +
      m.sum fun b n => (n : ℤ) *
        (2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ))) ≠ 2 → (τ x m) n = 0)
    (hvdeg : ∀ x m (k n : ℕ), (n : ℤ) + 2 * (k : ℤ) + (2 * numericalTangentFirstChernDegree
        (k := Complex) (X := Y.over.left) (TopologicalSpace.dim Y.over.left) x.1 - 2 * x.2 +
      m.sum fun b n => (n : ℤ) *
        (2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ))) ≠ 0 →
          ((v x m).coeff k) n = 0)
    (hval : letI : Module ℚ (LaurentPolynomial HC) := Module.compHom _ (algebraMap ℚ ℂ)
      DivisorShiftedFourierSolutionValue Y (fun b : I ×ₗ (ℕ ×ₗ ℤ) => (degree (ofLex b).1 : ℤ))
        (fun d => (d, (0 : ℤ))) h
        (fun d => c * (rd (e d) : ℂ)) τ v (fun x m p => (s • (IsNilpotent.exp
          (LaurentPolynomial.C h * LaurentPolynomial.T (-1)) * (G (input x.1 m)).coeff
            (x.2 + (rd (e x.1) - m.sum fun b n => (n : ℤ) * (ofLex (ofLex b).2).2)))).coeff p)) :
    ∃ (σ : Lam × ℤ → (BW →₀ ℕ) → HC) (u : Lam × ℤ → (BW →₀ ℕ) → Polynomial HC),
      (∀ x m, x.1 ∉ Eff ∨ (∃ j, Odd (θW j) ∧ 1 < m j) → σ x m = 0 ∧ u x m = 0) ∧
      (∀ x m (n : ℕ), (σ x m) n ≠ 0 → (n : ℤ) + (degLam x.1 - 2 * x.2) +
        m.sum (fun j n => (n : ℤ) * θW j) = 2) ∧
      (∀ x m (k n : ℕ), ((u x m).coeff k) n ≠ 0 → (n : ℤ) + 2 * (k : ℤ) +
        (degLam x.1 - 2 * x.2) + m.sum (fun j n => (n : ℤ) * θW j) = 0) ∧
      (∀ k : ℤ, k ≤ 0 → σ (0, k) 0 = if k = 0 then h else 0) ∧
      (∀ k : ℤ, k ≤ 0 → u (0, k) 0 = if k = 0 then Polynomial.C (s • (1 : HC)) else 0) ∧
      letI : Module ℚ (LaurentPolynomial HC) := Module.compHom _ (algebraMap ℚ ℂ)
      OrdinaryFourierSolutionConvergentValue Y θW (fun d => (push (e d), rd (e d))) σ u
        (fun x m p => (s • (IsNilpotent.exp
          (LaurentPolynomial.C h * LaurentPolynomial.T (-1)) *
            ∑ d ∈ (hfib x.1).toFinset, (G (series d m)).coeff x.2)).coeff p) := by
  let D : CenterSubstitutionData.{0} :=
    { Lam := Lam, instLam := inferInstance, BW := BW, instBW := inferInstance, Eff := Eff
      rk := rk, ZG := ZG, instZG := inferInstance, B := I ×ₗ (ℕ ×ₗ ℤ), instB := inferInstance
      DZc := DZc, RK := RK, DW := DW, instDW := inferInstance, coord := coord
      a := fun b d m => centerDescendantInputCoefficient φ series (ofLex b).1
        (ofLex (ofLex b).2).1 (ofLex (ofLex b).2).2 d m
      kOf := fun b => (ofLex (ofLex b).2).2, push := push, rd := rd, θW := θW
      labelDegree := fun b => (degree (ofLex b).1 : ℤ)
      wB := fun b => 2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ)
      degLam := degLam, wtZ := degLam.comp push - 2 • rd
      hrk := hrk, hEffTop := hEffTop, hDZrk := hDZrk, hDZTop := hDZTop, hpushEff := hpushEff
      hpushInj := hpushInj, hpushFin := hpushFin, hcoordEff := hcoordEff
      hcoordInj := hcoordInj, hfincoord := hfib, hk := hk, hkfin := hkfin
      ha00 := fun b => ha00 _ _ _
      hdeg := fun b d m h => (hdeg b d m h).1, hparity := fun b d m h => (hdeg b d m h).2
      hwtZ := fun y _ => by
        rw [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, AddMonoidHom.nsmul_apply,
          nsmul_eq_mul, Nat.cast_ofNat] }
  have hwtZ : ∀ d, D.wtZ (e d) = 2 * numericalTangentFirstChernDegree (k := Complex)
      (X := Y.over.left) (TopologicalSpace.dim Y.over.left) d := fun d =>
    (D.hwtZ (e d) ((hrange _).mpr ⟨d, rfl⟩)).symm.trans (hc1 d)
  have hbr : ∀ l ∈ D.Eff, ∀ m : D.BW →₀ ℕ, (∀ j, Odd (D.θW j) → m j ≤ 1) → ∀ k : ℤ,
      (Function.support fun x : D.ZG × (D.B →₀ ℕ) =>
        D.kappa x.1 x.2 (l, m) • (Function.extend e input 0 x.1 x.2).coeff k).Finite ∧
      ∑ d ∈ (D.hfincoord l).toFinset, (series d m).coeff k =
        ∑ᶠ x : D.ZG × (D.B →₀ ℕ),
          D.kappa x.1 x.2 (l, m) • (Function.extend e input 0 x.1 x.2).coeff k := by
    intro l hl m hm
    refine D.bridge_of_components e he hrange J hJodd hJorder input hinput series l hl m hm ?_
    intro p a
    refine (hbridge _ D.alpha (fun d => D.pushSeries (e d)) (fun b t => ?_) D.alpha_coeff_zero
      (fun d t => ?_) (l, m) ⟨(D.inputTwist_mem _).mpr (mem_effMonomialCone.mpr hl),
        (D.inputTwist_good _).mpr hm⟩ p a).trans (finsum_congr fun x => ?_)
    · rw [D.alpha_coeff, D.alphaCoeff_def]
    · exact D.pushSeries_coeff_of_mem ((hrange _).mpr ⟨d, rfl⟩) t
    · rw [D.kappa_def]
  have hex : ∀ d, Function.extend e input 0 (e d) = input d := fun d => he.extend_apply _ _ _
  refine D.exists_convergentValue_of_factors Y e he hrange hwtZ hdegLam (fun b => ?_)
    (Classical.arbitrary BW) ρ hδ c h hh hnil s hs G hG series (Function.extend e input 0)
    (fun dZ hdZ m => ?_) hbr (fun dZ m hb => ?_) hseries (fun dZ hdZ => ?_) τ v hv0 hsupp
    (fun x m n hn => hτdeg x m n ?_) (fun x m k n hn => hvdeg x m k n ?_) ?_
  · have hev : ∀ x y : ℤ, Even (2 - x - 2 * y - x) := fun x y => ⟨1 - x - y, by ring⟩
    exact hev _ _
  · rw [Function.extend_apply' _ _ _ fun h => hdZ ((hrange dZ).mpr h)]
    rfl
  · by_cases hd : ∃ d, e d = dZ
    · obtain ⟨d, rfl⟩ := hd
      rw [hex, D.input_of_repeated J hJodd input hinput d m hb]
    · rw [Function.extend_apply' _ _ _ hd]
      rfl
  · obtain ⟨d, rfl⟩ := (hrange dZ).mp hdZ
    rw [hex]
    exact D.input_order J hJorder input hinput d
  · rwa [← hwtZ]
  · rwa [← hwtZ]
  · simpa only [hex] using hval

end HodgeAtoms
