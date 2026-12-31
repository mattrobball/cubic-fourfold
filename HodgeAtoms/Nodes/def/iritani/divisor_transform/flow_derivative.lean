module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_degree
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_value_eq
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.heat_setup
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.taylor_derivative
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.taylor_data.api
import Mathlib.Tactic
public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum

namespace HodgeAtoms

variable (Y : SmoothProjectiveComplexVariety)
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]

local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
set_option quotPrecheck false in
local notation "Hc" => integerDegreePart ℂ
  (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k))

variable (B : (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ≃ₗ[ℂ] Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) → Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ t, ∃ c, b t = DirectSum.of _ (deg t) c)
    {L J : Type} [AddCommGroup L] [LinearOrder J] (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)

local notation "MV" => familyValue (familyTwist theta A hA)
local notation "MVa" => familyValue (familyTwist theta A hA)
  (novikovSeries theta A hA exponent character) (basisSolution Y B cor b deg) b

include hIn hb in
/-- Through any prescribed rank the full exponential-flow defect
of a factor pair has a single regular polynomial input. -/
theorem exists_divisorTaylorDerivative
    (hchar0 : character 0 = 1)
    (hcharAdd : ∀ d d', character (d + d') = character d * character d')
    (hexpAdd : ∀ d d', exponent (d + d') = exponent d + exponent d')
    (hexpZero : ∀ d, exponent d = 0 → d = 0)
    (hexpFibFinite : ∀ x : L, {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (wtL : L →+ ℤ) (hwtLeven : ∀ l, Even (wtL l))
    (hwtL : ∀ d, wtL (exponent d) = 2 *
      numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left)
        (TopologicalSpace.dim Y.over.left) d)
    (wt : L × (J →₀ ℕ) →+ ℤ)
    (hwt : ∀ l m, wt (l, m) = wtL l + m.sum fun j e => (e : ℤ) * theta j)
    (s ε : J) (hs : theta s = 2) (hε : theta ε = 2)
    (hAs : ∀ l m, (l, m + Finsupp.single s 1) ∈ A → (l, m) ∈ A)
    (hAε : ∀ l m, (l, m + Finsupp.single ε 1) ∈ A → (l, m) ∈ A)
    (rk : L × (J →₀ ℕ) →+ ℤ) (cut : L × (J →₀ ℕ) → ℕ)
    (hcut : ∀ k l m, (l, m + Finsupp.single s k) ∈ A →
      k ≤ cut (l,m) ∧ (k : ℤ) ≤ rk (l,m))
    (E : effectiveNumericalCurveClasses Y.structureMap → TwistSeries (familyTwist theta A hA))
    (hE : E = novikovSeries theta A hA exponent character)
    (S : Fin N → effectiveNumericalCurveClasses Y.structureMap × (Fin N →₀ ℕ) → ℕ → HC)
    (hS : S = basisSolution Y B cor b deg)
    (c : ℂ) (τ : L × (J →₀ ℕ) → HC) (v : L × (J →₀ ℕ) → Polynomial HC)
    (hp : FactorPair (familyTwist theta A hA) Hc wt c τ v) (bound : ℤ) :
    ∃ r : L × (J →₀ ℕ) → Polynomial HC,
      (∀ g, ¬ (g ∈ (familyTwist theta A hA).K ∧ (familyTwist theta A hA).good g) → r g = 0) ∧
      ∀ g, rk g ≤ bound → ∀ z, MV E S b τ r g z =
        ((g.2 ε : ℂ) + 1) • MV E S b τ v (g + (0, Finsupp.single ε 1)) (z - 1) -
          ∑ k ∈ Finset.Icc 2 (cut g), (((g.2 s + k).choose k : ℕ) : ℂ) •
            MV E S b τ v (g + (0, Finsupp.single s k)) (z - k) := by
  subst hE hS
  have hT : ∀ l m, ((l, m) ∈ A ∧ ∀ j, Odd (theta j) → m j ≤ 1) ↔
      ((l, m) ∈ (familyTwist theta A hA).K ∧ (familyTwist theta A hA).good (l, m)) := fun l m => by
    rw [familyTwist_mem_K, familyTwist_good]
  let τ' : L → (J →₀ ℕ) → HC := fun l m => τ (l, m)
  let v₀ : L → (J →₀ ℕ) → Polynomial HC := fun l m => v (l, m)
  have hτsupp : ∀ l m, (l, m) ∉ A → τ' l m = 0 := fun l m h =>
    hp.tau_supp _ fun h' => h ((hT l m).mpr h').1
  have hvsupp : ∀ l m, (l, m) ∉ A → v₀ l m = 0 := fun l m h =>
    hp.v_supp _ fun h' => h ((hT l m).mpr h').1
  have hτodd : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → τ' l m = 0 := fun l m ⟨j, hj, hlt⟩ =>
    hp.tau_supp _ fun h' => absurd (((hT l m).mpr h').2 j hj) (not_le.mpr hlt)
  have hvodd : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v₀ l m = 0 := fun l m ⟨j, hj, hlt⟩ =>
    hp.v_supp _ fun h' => absurd (((hT l m).mpr h').2 j hj) (not_le.mpr hlt)
  have htauW : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ' l m) n ≠ 0 →
      (n : ℤ) + wtL l + (m.sum fun j e => (e : ℤ) * theta j) = 2 := fun l m n hn => by
    have h1 := mem_integerDegreePart.mp (hp.tau_mem (l, m)) n hn
    rw [hwt] at h1
    omega
  have hvW : ∀ (l : L) (m : J →₀ ℕ) (k n : ℕ), ((v₀ l m).coeff k) n ≠ 0 →
      (n : ℤ) + 2 * (k : ℤ) + wtL l + (m.sum fun j e => (e : ℤ) * theta j) = 0 :=
    fun l m k n hn => by
      have h1 := mem_integerDegreePart.mp (hp.v_mem (l, m) k) n hn
      rw [hwt] at h1
      omega
  have hparity : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ' l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)) := fun l m n hn => by
    have h1 := htauW l m n hn
    obtain ⟨q, hq⟩ := hwtLeven l
    rw [← Int.odd_natCast, Int.odd_iff, Int.odd_iff]
    omega
  let out (l : L) (m : J →₀ ℕ) (z : ℤ) := MVa τ v (l,m) z
  have hout : OrdinaryFourierSolutionValue Y theta exponent character τ' v₀ out :=
    ordinaryFourierSolutionValue_familyValue_of_cone Y B cor b deg theta exponent character A hA
      hexpFibFinite hexpMem τ' v₀ hτsupp hp.tau_zero hvsupp hparity hIn hb
  have hbad (l : L) (m : J →₀ ℕ) (h : ∃ j, Odd (theta j) ∧ 1 < m j) (z : ℤ) :
      out l m z = 0 := by
    obtain ⟨j,hj,hlt⟩ := h
    exact familyValue_eq_zero _ _ _ _ _ _ (fun h' => absurd (((hT l m).mpr h').2 j hj)
      (not_le.mpr hlt)) z
  let term (a : J) (k : ℕ) (l : L) (m : J →₀ ℕ) (z : ℤ) :=
    (((m a + 1).ascFactorial k : ℕ) : ℤ) • out l (m + Finsupp.single a k) (z - k)
  have hder (a : J) (ha : theta a = 2)
      (hd : ∀ l m, (l,m+Finsupp.single a 1) ∈ A → (l,m) ∈ A) (k : ℕ) :
      ∃ u : L → (J →₀ ℕ) → Polynomial HC,
        (∀ l m, ¬ ((l,m) ∈ A ∧ (familyTwist theta A hA).good (l,m)) → u l m = 0) ∧
        OrdinaryFourierSolutionValue Y theta exponent character τ' u (term a k) := by
    obtain ⟨u,hu,hu',_,h⟩ := ordinaryFourierSolutionBulkDerivative_iterate Y theta exponent
      character A τ' v₀ out hchar0 hcharAdd hexpAdd hexpZero hexpFibFinite hexpMem hA hτsupp
      hvsupp hp.tau_zero hτodd hvodd hparity hout wtL hwtL htauW hvW a ha hd hbad k
    refine ⟨u,?_,h⟩
    intro l m hm
    by_cases hA' : (l,m) ∈ A
    · have hn : ¬ ∀ j, Odd (theta j) → m j ≤ 1 :=
        fun hh => hm ⟨hA',(familyTwist_good theta A hA _).mpr hh⟩
      push Not at hn
      exact hu' _ _ hn
    exact hu _ _ hA'
  have hlim (k : ℕ) (l : L) (m : J →₀ ℕ) (z : ℤ) (h : term s k l m z ≠ 0) :
      k ≤ cut (l,m) ∧ (k : ℤ) ≤ rk (l,m) := by
    apply hcut
    by_contra hn
    apply h
    unfold term out
    rw [familyValue_eq_zero _ _ _ _ _ _ (fun h' => hn ((hT _ _).mpr h').1),smul_zero]
  obtain ⟨r,hr,hrr⟩ := exists_rankLocalTaylorInput Y B cor hIn b deg hb theta exponent character
    A hA hexpMem τ' hτsupp (term ε 1) (term s) (hder ε hε hAε 1)
    (fun k _ => hder s hs hAs k) rk cut hlim bound
  refine ⟨r,hr,?_⟩
  rintro ⟨l,m⟩ hg z
  rw [hrr _ hg]
  congr 1
  · simp only [term,out,Prod.mk_add_mk,add_zero,show (m ε + 1).ascFactorial 1 = m ε + 1 by rw [Nat.ascFactorial_succ]; simp,Nat.cast_one]
    rw [← Int.cast_smul_eq_zsmul ℂ]
    push_cast
    all_goals rfl
  · apply Finset.sum_congr rfl
    intro k _
    unfold term out
    rw [Nat.ascFactorial_eq_factorial_mul_choose,← Int.cast_smul_eq_zsmul ℂ,smul_smul]
    push_cast
    rw [← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
    simp
end HodgeAtoms
