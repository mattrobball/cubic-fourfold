module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
public import Mathlib.Data.Finsupp.Single
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_exists
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.heat_solution
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical
open Polynomial

namespace HodgeAtoms

section

variable {L J : Type*} [AddCommGroup L] [LinearOrder J]

/-- Replace each power of the heat parameter `ε` by two powers of the variable `s`. -/
def heatFold (s ε : J) (g : L × (J →₀ ℕ)) : L × (J →₀ ℕ) :=
  (g.1, g.2.erase ε + Finsupp.single s (2 * g.2 ε))

theorem heatFold_def (s ε : J) (g : L × (J →₀ ℕ)) :
    heatFold s ε g = (g.1, g.2.erase ε + Finsupp.single s (2 * g.2 ε)) := by
  rfl

theorem heatFold_of_eq_zero (s ε : J) (g : L × (J →₀ ℕ)) (hg : g.2 ε = 0) :
    heatFold s ε g = g := by
  have h1 : g.2.erase ε = g.2 := Finsupp.erase_of_notMem_support fun h =>
    Finsupp.mem_support_iff.mp h hg
  rw [heatFold_def, hg, h1, mul_zero, Finsupp.single_zero, add_zero]

theorem heatFold_add_eps (s ε : J) (g : L × (J →₀ ℕ)) :
    heatFold s ε (g + (0, Finsupp.single ε 1)) =
      heatFold s ε g + (0, Finsupp.single s 1) + (0, Finsupp.single s 1) := by
  rw [heatFold_def, heatFold_def]
  refine Prod.ext ?_ ?_
  · show g.1 + 0 = g.1 + 0 + 0
    rw [add_zero, add_zero]
  · show (g.2 + Finsupp.single ε 1).erase ε + Finsupp.single s (2 * (g.2 + Finsupp.single ε 1 : J →₀ ℕ) ε) =
      g.2.erase ε + Finsupp.single s (2 * g.2 ε) + Finsupp.single s 1 + Finsupp.single s 1
    rw [Finsupp.erase_add, Finsupp.erase_single, add_zero, Finsupp.add_apply,
      Finsupp.single_eq_same, add_assoc, add_assoc, ← Finsupp.single_add, ← Finsupp.single_add]
    congr 2

theorem heatFold_add_s (s ε : J) (hsε : s ≠ ε) (g : L × (J →₀ ℕ)) :
    heatFold s ε (g + (0, Finsupp.single s 1)) = heatFold s ε g + (0, Finsupp.single s 1) := by
  rw [heatFold_def, heatFold_def]
  refine Prod.ext rfl ?_
  show (g.2 + Finsupp.single s 1).erase ε + Finsupp.single s (2 * (g.2 + Finsupp.single s 1 : J →₀ ℕ) ε) =
    g.2.erase ε + Finsupp.single s (2 * g.2 ε) + Finsupp.single s 1
  rw [Finsupp.erase_add, Finsupp.erase_single_ne hsε.symm, Finsupp.add_apply,
    Finsupp.single_eq_of_ne hsε.symm, add_zero, add_right_comm]

/-- The coefficient of `s ^ a ε ^ b` of the solution of the heat equation with initial value
`s ^ (a + 2 b)`. -/
def heatCoeff (a b : ℕ) : ℂ :=
  ((a + 2 * b).factorial : ℂ) * ((a.factorial : ℂ) * (b.factorial : ℂ))⁻¹

theorem heatCoeff_def (a b : ℕ) :
    heatCoeff a b = ((a + 2 * b).factorial : ℂ) * ((a.factorial : ℂ) * (b.factorial : ℂ))⁻¹ := by
  rfl

theorem heatCoeff_zero_right (a : ℕ) : heatCoeff a 0 = 1 := by
  have h : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  rw [heatCoeff_def, mul_zero, add_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
    mul_inv_cancel₀ h]

theorem heatCoeff_succ (a b : ℕ) : ((b : ℂ) + 1) * heatCoeff a (b + 1) =
    (((a : ℂ) + 1) * ((a : ℂ) + 2)) * heatCoeff (a + 2) b := by
  have ha : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  have hb : (b.factorial : ℂ) ≠ 0 := by exact_mod_cast b.factorial_ne_zero
  have h1 : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  have h2 : (a : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a + 1)
  have h3 : (b : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
  rw [heatCoeff_def, heatCoeff_def, show a + 2 * (b + 1) = a + 2 + 2 * b by ring,
    Nat.factorial_succ (a + 1), Nat.factorial_succ a, Nat.factorial_succ b]
  push_cast
  rw [show (a : ℂ) + 1 + 1 = a + 2 by ring]
  field_simp

variable {θ : J → ℤ} {A : AddSubmonoid (L × (J →₀ ℕ))}
    {hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite}
    {D I H : Type*} [LinearOrder I] [Ring H] [Module ℂ H]
    [AddCommMonoid D] [Fintype I] {Hc : ℤ → Submodule ℂ H} {wt rk : L × (J →₀ ℕ) →+ ℤ}
    {E : D → TwistSeries (familyTwist θ A hA)} {S : I → D × (I →₀ ℕ) → ℕ → H}
    {b : Module.Basis I ℂ H} {deg : I → ℤ} {wD : D → ℤ}

/-- The heat flow of a value `M(τ)v` in the variable `s`, with heat parameter `ε`, is again of the
form `M(τ')v'`. The hypothesis `hder` says that the heat operator sends values `M(τ)v` to values
`M(τ)r`, up to a shift of the exponents. -/
theorem exists_factorPair_heatFlow
    (h : SolutionData (familyTwist θ A hA) Hc wt rk E S b deg wD) (c : ℂ) (hc : c ≠ 0)
    (hone : (1 : H) ∈ Hc 0) (s ε : J) (hsε : s ≠ ε) (hs : ¬ Odd (θ s)) (hε : ¬ Odd (θ ε))
    (hwts : wt (0, Finsupp.single s 1) = 0) (hwtε : wt (0, Finsupp.single ε 1) = -2)
    (hrk : 2 * rk (0, Finsupp.single s 1) < rk (0, Finsupp.single ε 1))
    (hE : ∀ d g, (E d).coeff g ≠ 0 → g.2 ε = 0)
    (hfoldA : ∀ g, heatFold s ε g ∈ A → g ∈ A) (e₀ : L)
    (hder : ∀ τ v, FactorPair (familyTwist θ A hA) Hc wt c τ v → ∃ r : L × (J →₀ ℕ) → H[X],
      (∀ g, ¬ (g ∈ (familyTwist θ A hA).K ∧ (familyTwist θ A hA).good g) → r g = 0) ∧
      ∀ g z, familyValue (familyTwist θ A hA) E S b τ r (g + (e₀, 0)) z =
        ((g.2 ε : ℂ) + 1) • familyValue (familyTwist θ A hA) E S b τ v
          (g + (0, Finsupp.single ε 1)) (z - 1) -
          (((g.2 s : ℂ) + 1) * ((g.2 s : ℂ) + 2)) • familyValue (familyTwist θ A hA) E S b τ v
            (g + (0, Finsupp.single s 1) + (0, Finsupp.single s 1)) (z - 2))
    {τ : L × (J →₀ ℕ) → H} {v : L × (J →₀ ℕ) → H[X]}
    (hp : FactorPair (familyTwist θ A hA) Hc wt c τ v) :
    ∃ τ' v', FactorPair (familyTwist θ A hA) Hc wt c τ' v' ∧ ∀ g z,
      familyValue (familyTwist θ A hA) E S b τ' v' g z = if ∀ j, Odd (θ j) → g.2 j ≤ 1 then
        heatCoeff (g.2 s) (g.2 ε) •
          familyValue (familyTwist θ A hA) E S b τ v (heatFold s ε g) (z - g.2 ε) else 0 := by
  let MV := familyValue (familyTwist θ A hA) E S b τ v
  let W₀ : L × (J →₀ ℕ) → ℤ → H := fun g z => if ∀ j, Odd (θ j) → g.2 j ≤ 1 then
    heatCoeff (g.2 s) (g.2 ε) • MV (heatFold s ε g) (z - g.2 ε) else 0
  have hiff : ∀ g : L × (J →₀ ℕ), (¬ ∃ g', g = g' + (0, Finsupp.single ε 1)) ↔ g.2 ε = 0 := by
    intro g
    rw [not_iff_comm]
    constructor
    · intro hg
      refine ⟨(g.1, g.2 - Finsupp.single ε 1), Prod.ext (add_zero _).symm ?_⟩
      exact (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hg))).symm
    · rintro ⟨g', rfl⟩
      show g'.2 ε + (Finsupp.single ε 1 : J →₀ ℕ) ε ≠ 0
      rw [Finsupp.single_eq_same]
      exact Nat.succ_ne_zero _
  have hWe : ∀ g : L × (J →₀ ℕ), g.2 ε = 0 → ∀ z, W₀ g z = MV g z := by
    intro g hg z
    show (if ∀ j, Odd (θ j) → g.2 j ≤ 1 then _ else (0 : H)) = _
    by_cases hgood : ∀ j, Odd (θ j) → g.2 j ≤ 1
    · rw [ite_eq_left hgood, hg, heatCoeff_zero_right, one_smul, heatFold_of_eq_zero s ε g hg,
        Nat.cast_zero, sub_zero]
    · rw [ite_eq_right hgood]
      exact (familyValue_eq_zero E S b τ v g (fun h1 => hgood ((familyTwist_good θ A hA g).mp h1.2))
        z).symm
  have hwtfold : ∀ g : L × (J →₀ ℕ), wt (heatFold s ε g) = wt g + 2 * g.2 ε := by
    intro g
    have h1 : g = (g.1, g.2.erase ε) + g.2 ε • ((0, Finsupp.single ε 1) : L × (J →₀ ℕ)) := by
      refine Prod.ext ?_ ?_
      · show g.1 = g.1 + g.2 ε • (0 : L)
        rw [smul_zero, add_zero]
      · show g.2 = g.2.erase ε + g.2 ε • Finsupp.single ε 1
        rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.erase_add_single]
    have h2 : heatFold s ε g =
        (g.1, g.2.erase ε) + (2 * g.2 ε) • ((0, Finsupp.single s 1) : L × (J →₀ ℕ)) := by
      rw [heatFold_def]
      refine Prod.ext ?_ ?_
      · show g.1 = g.1 + (2 * g.2 ε) • (0 : L)
        rw [smul_zero, add_zero]
      · show g.2.erase ε + Finsupp.single s (2 * g.2 ε) =
          g.2.erase ε + (2 * g.2 ε) • Finsupp.single s 1
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have h3 := congrArg wt h1
    rw [map_add, map_nsmul, hwtε, nsmul_eq_mul] at h3
    rw [h2, map_add, map_nsmul, hwts, smul_zero, add_zero, h3]
    ring
  have hεε : ∀ g : L × (J →₀ ℕ), (g + (0, Finsupp.single ε 1)).2 ε = g.2 ε + 1 := fun g => by
    show g.2 ε + (Finsupp.single ε 1 : J →₀ ℕ) ε = _
    rw [Finsupp.single_eq_same]
  have hεs : ∀ g : L × (J →₀ ℕ), (g + (0, Finsupp.single ε 1)).2 s = g.2 s := fun g => by
    show g.2 s + (Finsupp.single ε 1 : J →₀ ℕ) s = _
    rw [Finsupp.single_eq_of_ne hsε, add_zero]
  have hsε' : ∀ g : L × (J →₀ ℕ), (g + (0, Finsupp.single s 1)).2 ε = g.2 ε := fun g => by
    show g.2 ε + (Finsupp.single s 1 : J →₀ ℕ) ε = _
    rw [Finsupp.single_eq_of_ne hsε.symm, add_zero]
  have hss : ∀ g : L × (J →₀ ℕ), (g + (0, Finsupp.single s 1)).2 s = g.2 s + 1 := fun g => by
    show g.2 s + (Finsupp.single s 1 : J →₀ ℕ) s = _
    rw [Finsupp.single_eq_same]
  have hgood : ∀ (g : L × (J →₀ ℕ)) (i : J), ¬ Odd (θ i) →
      ((∀ j, Odd (θ j) → (g + (0, Finsupp.single i 1)).2 j ≤ 1) ↔ ∀ j, Odd (θ j) → g.2 j ≤ 1) := by
    intro g i hi
    refine forall_congr' fun j => imp_congr_right fun hj => ?_
    have hij : j ≠ i := fun h => hi (h ▸ hj)
    show g.2 j + (Finsupp.single i 1 : J →₀ ℕ) j ≤ 1 ↔ _
    rw [Finsupp.single_eq_of_ne hij, add_zero]
  refine exists_factorPair_heat h c hc hone (0, Finsupp.single s 1)
    (0, Finsupp.single ε 1) (e₀, 0) hrk
    (fun g => ⟨g - (e₀, 0), ?_⟩) ?_ ?_ ?_ (fun g => (g.2 ε : ℂ) + 1)
    (fun g => ((g.2 s : ℂ) + 1) * ((g.2 s : ℂ) + 2)) ?_ W₀ ?_ ?_ ?_ ?_ ?_
    ⟨τ, v, hp, fun g hg z => (hWe g ((hiff g).mp hg) z).symm⟩ hder
  · refine Prod.ext (sub_add_cancel _ _).symm ?_
    show g.2 = g.2 - 0 + 0
    rw [tsub_zero, add_zero]
  · intro a a' g hab
    by_contra hn
    rw [not_or, hiff, hiff] at hn
    have h1 := congrArg (fun x : L × (J →₀ ℕ) => x.2 ε) hab
    change (a + a').2 ε = (g + (0, Finsupp.single ε 1)).2 ε at h1
    rw [hεε, show (a + a').2 ε = a.2 ε + a'.2 ε from rfl, hn.1, hn.2] at h1
    omega
  · exact fun d g hg => (hiff g).mpr (hE d g hg)
  · exact (hiff 0).mpr rfl
  · intro g
    exact_mod_cast Nat.succ_ne_zero (g.2 ε)
  · intro z
    rw [hWe 0 rfl z, show MV 0 z = _ from familyValue_zero h hp.tau_zero z, hp.v_zero, coeff_C]
    by_cases hz : z = 0
    · rw [ite_eq_left hz, ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right hz]
      by_cases hz' : 0 ≤ z
      · rw [ite_eq_left hz', ite_eq_right (by omega)]
      · exact ite_eq_right hz'
  · intro g hg z
    show (if ∀ j, Odd (θ j) → g.2 j ≤ 1 then _ else (0 : H)) = 0
    by_cases h1 : ∀ j, Odd (θ j) → g.2 j ≤ 1
    · rw [ite_eq_left h1, show MV (heatFold s ε g) (z - g.2 ε) = 0 from
        familyValue_eq_zero E S b τ v _ (fun h2 => hg ⟨(familyTwist_mem_K θ A hA g).mpr
          (hfoldA g ((familyTwist_mem_K θ A hA _).mp h2.1)), (familyTwist_good θ A hA g).mpr h1⟩) _, smul_zero]
    · exact ite_eq_right h1
  · intro g z
    show (if ∀ j, Odd (θ j) → g.2 j ≤ 1 then _ else (0 : H)) ∈ _
    by_cases h1 : ∀ j, Odd (θ j) → g.2 j ≤ 1
    · rw [ite_eq_left h1]
      refine Submodule.smul_mem _ _ ?_
      have h2 := familyValue_mem h hp.tau_mem 0
        (fun g k => by rw [zero_sub]; exact hp.v_mem g k) (heatFold s ε g) (z - g.2 ε)
      rw [hwtfold, show (0 : ℤ) - (wt g + 2 * g.2 ε) - 2 * (z - g.2 ε) = - wt g - 2 * z by
        ring] at h2
      exact h2
    · rw [ite_eq_right h1]
      exact zero_mem _
  · intro g
    obtain ⟨M, hM⟩ := familyValue_eventually h τ v hp.tau_zero (heatFold s ε g)
    refine ⟨M + g.2 ε, fun z hz => ?_⟩
    show (if ∀ j, Odd (θ j) → g.2 j ≤ 1 then _ else (0 : H)) = 0
    rw [show MV (heatFold s ε g) (z - g.2 ε) = 0 from hM _ (by push_cast at hz; omega), smul_zero,
      ite_self]
  · intro g z
    show ((g.2 ε : ℂ) + 1) • (if ∀ j, Odd (θ j) → (g + (0, Finsupp.single ε 1)).2 j ≤ 1 then _
      else (0 : H)) = (((g.2 s : ℂ) + 1) * ((g.2 s : ℂ) + 2)) •
        (if ∀ j, Odd (θ j) → (g + (0, Finsupp.single s 1) + (0, Finsupp.single s 1)).2 j ≤ 1 then _
          else (0 : H))
    by_cases h1 : ∀ j, Odd (θ j) → g.2 j ≤ 1
    · rw [ite_eq_left ((hgood g ε hε).mpr h1),
        ite_eq_left ((hgood _ s hs).mpr ((hgood g s hs).mpr h1)), heatFold_add_eps,
        heatFold_add_s s ε hsε, heatFold_add_s s ε hsε, hεε, hεs, hss, hss, hsε', hsε',
        smul_smul, smul_smul, heatCoeff_succ]
      congr 2
      push_cast
      ring
    · rw [ite_eq_right (fun h2 => h1 ((hgood g ε hε).mp h2)),
        ite_eq_right (fun h2 => h1 ((hgood g s hs).mp ((hgood _ s hs).mp h2))), smul_zero,
        smul_zero]

end

end HodgeAtoms
