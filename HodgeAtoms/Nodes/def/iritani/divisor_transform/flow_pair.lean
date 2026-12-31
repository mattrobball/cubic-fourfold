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
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.flow_derivative
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.exponential_flow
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
/-- Taylor evolution from a factored face preserves ordinary factorization.
The recurrence itself propagates the weight bound. -/
theorem exists_divisorTaylorPair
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
    (wD : effectiveNumericalCurveClasses Y.structureMap → ℤ)
    (hSD : SolutionData (familyTwist theta A hA) Hc wt rk E S b (fun i => (deg i : ℤ)) wD)
    (hone : (1 : HC) ∈ Hc 0)
    (hsε : s ≠ ε)
    (hrs : ∀ k, rk (0,Finsupp.single s k) = 0)
    (hrε : 0 < rk (0,Finsupp.single ε 1))
    (W : L × (J →₀ ℕ) → ℤ → HC)
    (hsupp : ∀ g, ¬ (g ∈ (familyTwist theta A hA).K ∧ (familyTwist theta A hA).good g) →
      ∀ z, W g z = 0)
    (hstep : ∀ g z, ((g.2 ε : ℂ) + 1) • W (g + (0, Finsupp.single ε 1)) (z - 1) =
      ∑ k ∈ Finset.Icc 2 (cut g), (((g.2 s + k).choose k : ℕ) : ℂ) •
        W (g + (0, Finsupp.single s k)) (z - k))
    (hbase : ∃ τ v, FactorPair (familyTwist theta A hA) Hc wt 1 τ v ∧
      ∀ g, g.2 ε = 0 → ∀ z, MV E S b τ v g z = W g z) :
    ∃ τ v, FactorPair (familyTwist theta A hA) Hc wt 1 τ v ∧
      ∀ g z, MV E S b τ v g z = W g z := by
  let G := L × (J →₀ ℕ)
  let u : G := (0,Finsupp.single ε 1)
  let ν (g : L × (J →₀ ℕ)) := (g.2 ε : ℂ) + 1
  have hn (g : G) : ν g ≠ 0 := by
    unfold ν
    exact_mod_cast Nat.succ_ne_zero (g.2 ε)
  have hpos (g : L × (J →₀ ℕ)) : (∃ g', g = g' + u) ↔ 0 < g.2 ε := by
    constructor
    · rintro ⟨g',rfl⟩
      change 0 < (g'.2 + Finsupp.single ε 1 : J →₀ ℕ) ε
      simp
    · intro h
      refine ⟨(g.1,g.2 - Finsupp.single ε 1),Prod.ext (add_zero _).symm ?_⟩
      exact (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)).symm
  obtain ⟨τ₀,v₀,hp₀,hf⟩ := hbase
  have hzero (z : ℤ) : W 0 z = if z = 0 then (1 : ℂ) • (1 : HC) else 0 := by
    rw [← hf 0 rfl z,familyValue_zero hSD hp₀.tau_zero,hp₀.v_zero,Polynomial.coeff_C]
    split_ifs <;> first | rfl | omega
  have hmem : ∀ n : ℕ, ∀ g : L × (J →₀ ℕ), g.2 ε = n →
      ∀ z, W g z ∈ Hc (-wt g - 2*z) := by
    intro n
    induction n with
    | zero =>
      intro g hg z
      rw [← hf g hg]
      simpa only [zero_sub] using familyValue_mem hSD hp₀.tau_mem 0 (v := v₀)
        (fun q j => by rw [zero_sub]; exact hp₀.v_mem q j) g z
    | succ n ih =>
      intro g hg z
      obtain ⟨p,rfl⟩ := (hpos g).mpr (by omega)
      have hp : p.2 ε = n := by
        change (p.2 + Finsupp.single ε 1 : J →₀ ℕ) ε = n+1 at hg
        simpa using hg
      have h := hstep p (z+1)
      rw [add_sub_cancel_right] at h
      have hw : W (p+u) z = (ν p)⁻¹ • ∑ k ∈ Finset.Icc 2 (cut p),
          (((p.2 s + k).choose k : ℕ) : ℂ) • W (p + (0,Finsupp.single s k)) (z+1-k) := by
        rw [← h]
        exact (inv_smul_smul₀ (hn p) _).symm
      rw [hw]
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro k _
      apply Submodule.smul_mem
      have hw' : -wt (p+u) - 2*z =
          -wt (p+(0,Finsupp.single s k)) - 2*(z+1-k) := by
        unfold u
        rw [map_add,map_add,hwt 0 (Finsupp.single ε 1),hwt 0 (Finsupp.single s k),
          Finsupp.sum_single_index (by simp),Finsupp.sum_single_index (by simp),hs,hε]
        push_cast
        ring
      rw [hw']
      exact ih _ (by simp [Finsupp.single_eq_of_ne (Ne.symm hsε),hp]) _
  have hdeg (g : G) := hmem _ g rfl
  have hbdd (g : G) : ∃ M : ℕ, ∀ z : ℤ, (M : ℤ) ≤ z → W g z = 0 := by
    refine ⟨(-wt g).toNat+1,fun z hz => ?_⟩
    ext n
    rw [DirectSum.zero_apply]
    by_contra hne
    have := mem_integerDegreePart.mp (hdeg g z) n hne
    omega
  let F (w : G → ℤ → HC) (g : L × (J →₀ ℕ)) (z : ℤ) :=
    ∑ k ∈ Finset.Icc 2 (cut g), (((g.2 s+k).choose k : ℕ) : ℂ) •
      w (g+(0,Finsupp.single s k)) (z-k)
  refine exists_factorPair_expFlow hSD 1 one_ne_zero hone u 0
    (fun g => ⟨g,(add_zero g).symm⟩) ?_ ?_ ?_ ν hn W hzero hsupp hdeg hbdd F ?_ hstep
    ⟨τ₀,v₀,hp₀,fun g hg => hf g (Nat.eq_zero_of_not_pos (mt (hpos g).mpr hg))⟩ ?_
  · intro a b g h
    rw [hpos,hpos]
    have hh := congrArg (fun q : L × (J →₀ ℕ) => q.2 ε) h
    simp [u] at hh
    omega
  · intro d g h
    rw [hE] at h
    rw [hpos,novikovSeries_coeff_ne_zero theta A hA exponent character d g h]
    simp
  · rw [hpos]
    simp
  · intro w w' g z hh
    apply Finset.sum_congr rfl
    intro k _
    rw [hh _ (by unfold u; rw [map_add,map_add,hrs]; omega)]
  · intro τ v hp bound
    obtain ⟨r,hr,h⟩ := exists_divisorTaylorDerivative Y B cor hIn b deg hb theta exponent character
      A hA hchar0 hcharAdd hexpAdd hexpZero hexpFibFinite hexpMem wtL hwtLeven hwtL wt hwt
      s ε hs hε hAs hAε rk cut hcut E hE S hS 1 τ v hp bound
    refine ⟨r,hr,fun g hg z => ?_⟩
    rw [add_zero]
    exact h g hg z
end HodgeAtoms
