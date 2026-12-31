module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.product_relations
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.cor_divisor_unit
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.cor_degree_zero
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.ample
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_reduction
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.change.effective_curve_antidiagonal

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped Classical DirectSum

namespace HodgeAtoms

variable (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]

local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ

variable {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) (deg : Fin N → ℕ)
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of
        (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (deg t) x)
    (B : (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ≃ₗ[ℂ] Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) → Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)

local notation "toC" => DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
set_option quotPrecheck false in
local notation "fac" => fun (i : Fin N) (P : Fin N →₀ ℕ) =>
  ((fourierLeftBulkCoefficient (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i P : ℤ) : ℂ)

/-- The fundamental solution at inverse loop power zero. -/
theorem basisSolution_zero (t : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap)
    (P : Fin N →₀ ℕ) :
    basisSolution Y B cor b deg t (d, P) 0 = if d = 0 ∧ P = 0 then b t else 0 := by
  rw [basisSolution_def, genusZeroFundamentalSolution_zero]

/-- The fundamental solution at the trivial exponents. -/
theorem basisSolution_zero_zero (t : Fin N) (j : ℕ) :
    basisSolution Y B cor b deg t (0, 0) j = if j = 0 then b t else 0 := by
  obtain - | k := j
  · rw [basisSolution_zero, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]
  · rw [basisSolution_def, genusZeroFundamentalSolution_succ, ite_eq_left ⟨rfl, rfl⟩,
      ite_eq_right (Nat.succ_ne_zero k)]

/-- The fundamental solution vanishes at monomials with a repeated odd letter. -/
theorem basisSolution_of_repeated (t : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap)
    (P : Fin N →₀ ℕ) (hP : ∃ i, decide (deg i % 2 = 1) = true ∧ 1 < P i) (j : ℕ) :
    basisSolution Y B cor b deg t (d, P) j = 0 := by
  obtain ⟨i, hi, hlt⟩ := hP
  have h0 : ¬ (d = 0 ∧ P = 0) := by
    rintro ⟨-, rfl⟩
    exact absurd hlt (Nat.not_lt_zero 1)
  obtain - | k := j
  · rw [basisSolution_zero, ite_eq_right h0]
  · rw [basisSolution_def, genusZeroFundamentalSolution_succ, ite_eq_right h0,
      descendantBulkCoefficient_of_repeated _ _ _
        ⟨i, Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hlt)), hi, hlt⟩, map_zero, smul_zero]

section

variable (r : Fin N) (hr : Even (deg r)) (P : Fin N →₀ ℕ)
    (hP : ∀ l, decide (deg l % 2 = 1) = true → P l ≤ 1)

include hr hP

private theorem fac_even : fac r P = (P r : ℂ) + 1 := by
  have hr' : ¬ Odd (if decide (deg r % 2 = 1) then (1 : ℤ) else 0) := by
    rw [odd_parityLabel]
    exact Nat.not_odd_iff_even.mpr hr
  dsimp only
  rw [fourierLeftBulkCoefficient_of_not_repeated, ite_eq_right hr', pow_zero, one_mul]
  · push_cast
    rfl
  · rintro ⟨i, hi, hlt⟩
    have hi' : Odd (deg i) := (odd_parityLabel _).mp hi
    have hir : i ≠ r := fun h => Nat.not_odd_iff_even.mpr hr (h ▸ hi')
    rw [Finsupp.single_eq_of_ne hir, add_zero] at hlt
    exact absurd (hP i (decide_eq_true (Nat.odd_iff.mp hi'))) (not_le.mpr hlt)

end

include hb hIn

/-- The quantum differential equation at an exponent, with the product written out. -/
private theorem qde (ω : AmpleRealDivisorClass Y.scheme) (i t : Fin N)
    (d : effectiveNumericalCurveClasses Y.structureMap) (P : Fin N →₀ ℕ) (j : ℕ)
    (hP : ∀ l, decide (deg l % 2 = 1) = true → P l ≤ 1) :
    letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
      effectiveCurveAntidiagonal Y.structureMap ω
    fac i P • basisSolution Y B cor b deg t (d, P + Finsupp.single i 1) (j + 1) =
      ∑ dd ∈ Finset.antidiagonal d, ∑ PP ∈ Finset.antidiagonal P,
        (((bulkKoszulSign (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0)
            ((PP.1.toMultiset.sort (· ≤ ·) ++ PP.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) •
          ∑ o : Fin N, (b.repr (bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor
              (b i) (decide (deg i % 2 = 1)) (b t) dd.1 PP.1)) o •
            basisSolution Y B cor b deg o (dd.2, PP.2) j) := by
  simp only [basisSolution_def]
  exact bulkQDEOrdinaryTangentExpansion Y b deg hb B cor hIn ω i t d P j hP

/-- The derivatives of the solution at the unit are the solutions at the other basis vectors. -/
theorem basisSolution_unit_derivative (u : Fin N) (hu : b u = 1) (hdu : deg u = 0) (i : Fin N)
    (d : effectiveNumericalCurveClasses Y.structureMap) (P : Fin N →₀ ℕ) (j : ℕ)
    (hP : ∀ l, decide (deg l % 2 = 1) = true → P l ≤ 1) :
    fac i P • basisSolution Y B cor b deg u (d, P + Finsupp.single i 1) (j + 1) =
      basisSolution Y B cor b deg i (d, P) j := by
  obtain ⟨ω⟩ := smoothProjectiveComplexVariety_exists_ample Y
  letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  rw [qde Y b deg hb B cor hIn ω i u d P j hP]
  rw [Finset.sum_eq_single ((0 : effectiveNumericalCurveClasses Y.structureMap), d),
    Finset.sum_eq_single ((0 : Fin N →₀ ℕ), P)]
  · dsimp only
    rw [bulkProdOrd_unit Y b deg hb B cor hIn u hu hdu, ite_eq_left ⟨rfl, rfl⟩,
      bulkKoszulSign_sort_append, bulkCrossExp_def, Finsupp.sum_zero_index, pow_zero, Int.cast_one,
      one_smul, Finset.sum_eq_single i]
    · rw [Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
    · intro o _ ho
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne ho, zero_smul]
    · exact fun h => absurd (Finset.mem_univ i) h
  · intro PP hPP hne
    have h1 : ¬ ((0 : effectiveNumericalCurveClasses Y.structureMap) = 0 ∧ PP.1 = 0) := by
      rintro ⟨-, h1⟩
      refine hne (Prod.ext h1 ?_)
      have h2 := Finset.mem_antidiagonal.mp hPP
      rwa [h1, zero_add] at h2
    dsimp only
    rw [bulkProdOrd_unit Y b deg hb B cor hIn u hu hdu, ite_eq_right h1, map_zero]
    simp only [Finsupp.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero]
  · exact fun h => absurd (Finset.mem_antidiagonal.mpr (zero_add P)) h
  · intro dd hdd hne
    refine Finset.sum_eq_zero fun PP _ => ?_
    have h1 : ¬ (dd.1 = 0 ∧ PP.1 = 0) := by
      rintro ⟨h1, -⟩
      refine hne (Prod.ext h1 ?_)
      have h2 := Finset.mem_antidiagonal.mp hdd
      rwa [h1, zero_add] at h2
    rw [bulkProdOrd_unit Y b deg hb B cor hIn u hu hdu, ite_eq_right h1, map_zero]
    simp only [Finsupp.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero]
  · exact fun h => absurd (Finset.mem_antidiagonal.mpr (zero_add d)) h

/-- For a class of even degree the two mixed derivatives of the solution agree. -/
private theorem solution_mixed (r : Fin N) (hr : Even (deg r)) (t : Fin N)
    (d : effectiveNumericalCurveClasses Y.structureMap) (P : Fin N →₀ ℕ) (j : ℕ)
    (hP : ∀ l, decide (deg l % 2 = 1) = true → P l ≤ 1) :
    ((P r : ℂ) + 1) • basisSolution Y B cor b deg t (d, P + Finsupp.single r 1) (j + 1) =
      fac t P • basisSolution Y B cor b deg r (d, P + Finsupp.single t 1) (j + 1) := by
  obtain ⟨ω⟩ := smoothProjectiveComplexVariety_exists_ample Y
  rw [← fac_even deg r hr P hP, qde Y b deg hb B cor hIn ω r t d P j hP,
    qde Y b deg hb B cor hIn ω t r d P j hP]
  refine Finset.sum_congr rfl fun dd _ => Finset.sum_congr rfl fun PP _ => ?_
  rw [bulkProdOrd_comm Y b deg hb B cor hIn r hr t]

/-- The string relation for the fundamental solution: adding the unit once more. -/
theorem basisSolution_string (u : Fin N) (hu : b u = 1) (hdu : deg u = 0) (t : Fin N)
    (d : effectiveNumericalCurveClasses Y.structureMap) (P : Fin N →₀ ℕ) (j : ℕ) :
    ((P u : ℂ) + 1) • basisSolution Y B cor b deg t (d, P + Finsupp.single u 1) j =
      if j = 0 then 0 else basisSolution Y B cor b deg t (d, P) (j - 1) := by
  obtain - | k := j
  · rw [basisSolution_zero, ite_eq_right, smul_zero, ite_eq_left rfl]
    rintro ⟨-, h⟩
    have h1 := DFunLike.congr_fun h u
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.zero_apply] at h1
    omega
  rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
  by_cases hP : ∀ l, decide (deg l % 2 = 1) = true → P l ≤ 1
  · rw [solution_mixed Y b deg hb B cor hIn u (hdu ▸ Even.zero) t d P k hP,
      basisSolution_unit_derivative Y b deg hb B cor hIn u hu hdu t d P k hP]
  · push Not at hP
    obtain ⟨l, hl, hlt⟩ := hP
    rw [basisSolution_of_repeated Y b deg B cor t d P ⟨l, hl, hlt⟩,
      basisSolution_of_repeated Y b deg B cor t d _ ⟨l, hl, ?_⟩, smul_zero]
    rw [Finsupp.add_apply]
    omega

omit hb in
/-- The solution at a divisor class, in terms of the solution at the unit. -/
private theorem solution_divisor_class (u : Fin N) (hu : b u = 1) (hdu : deg u = 0)
    (r : Fin N) (hdr : deg r = 2)
    (ρ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2))
    (hbr : b r = (toC (DirectSum.of _ 2 ρ) : HC))
    (d : effectiveNumericalCurveClasses Y.structureMap) (δ : ℚ)
    (hδ : ∀ β ∈ representedStableMapHomologyClasses Y.over d,
      ((TopCat.of (ComplexPoint Y.over)).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ 2 ρ).hom
          ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
            (TopCat.of (ComplexPoint Y.over)) 2
            (HodgeAtoms.IntegralKronecker.homologyComparison
              (TopCat.of (ComplexPoint Y.over)) 2 β)) = δ)
    (hδ0 : d = 0 → δ = 0) (Q : Fin N →₀ ℕ) (hQ : Q ≠ 0) (k : ℕ) :
    basisSolution Y B cor b deg r (d, Q) (k + 1) =
      (δ : ℂ) • basisSolution Y B cor b deg u (d, Q) (k + 2) +
        b r * basisSolution Y B cor b deg u (d, Q) (k + 1) := by
  have h0 : ¬ (d = 0 ∧ Q = 0) := fun h => hQ h.2
  have hr' : decide (deg r % 2 = 1) = false := by rw [hdr]; rfl
  have hu' : decide (deg u % 2 = 1) = false := by rw [hdu]; rfl
  have hS : ∀ (s : Fin N), decide (deg s % 2 = 1) = false → ∀ j : ℕ,
      basisSolution Y B cor b deg s (d, Q) (j + 1) =
        B.symm (descendantBulkCoefficient (fun k => decide (deg k % 2 = 1)) Q
          fun word => cor d j (b s :: word.map b)) := by
    intro s hs j
    rw [basisSolution_def, genusZeroFundamentalSolution_succ, ite_eq_right h0, hs,
      ite_eq_right Bool.false_ne_true, pow_zero, one_smul]
  let Φ : Module.Dual ℂ HC →ₗ[ℂ] Module.Dual ℂ HC := LinearMap.lcomp ℂ ℂ (LinearMap.mulLeft ℂ (b r))
  have hΦ : ∀ φ y, Φ φ y = φ (b r * y) := fun _ _ => rfl
  have hBΦ : ∀ φ, B.symm (Φ φ) = b r * B.symm φ := by
    intro φ
    refine B.injective (LinearMap.ext fun y => ?_)
    have hc : B.symm φ * b r = b r * B.symm φ := by
      rw [hbr]
      exact (commute_rational_degree_two Y ρ (B.symm φ)).eq
    rw [LinearEquiv.apply_symm_apply, hΦ, ← hc, pairing_mul_assoc Y B cor hIn,
      LinearEquiv.apply_symm_apply]
  have hword : descendantBulkCoefficient (fun k => decide (deg k % 2 = 1)) Q
      (fun word => cor d k (b r :: word.map b)) =
      descendantBulkCoefficient (fun k => decide (deg k % 2 = 1)) Q
        (fun word => (((δ : ℂ) • LinearMap.id (R := ℂ) (M := Module.Dual ℂ HC)).restrictScalars ℚ)
          (cor d (k + 1) (b u :: word.map b)) +
          (Φ.restrictScalars ℚ) (cor d k (b u :: word.map b))) := by
    refine descendantBulkCoefficient_congr _ Q _ _ fun word hw => LinearMap.ext fun y => ?_
    have hlen : 1 ≤ (word.map b).length := by
      rw [List.length_map, hw]
      exact Nat.one_le_iff_ne_zero.mpr fun h => hQ ((Finsupp.degree_eq_zero_iff Q).mp h)
    have h1 := cor_divisor_unit Y B cor hIn ρ d δ hδ hδ0 k (word.map b) (Or.inr hlen) y
    rw [← hbr, ← hu] at h1
    exact h1
  rw [hS r hr' k, hS u hu' (k + 1), hS u hu' k, hword, descendantBulkCoefficient_add,
    ← descendantBulkCoefficient_map, ← descendantBulkCoefficient_map, map_add]
  refine congrArg₂ (· + ·) ?_ (hBΦ _)
  exact map_smul B.symm (δ : ℂ) _

/-- The divisor relation for the fundamental solution: adding a rational class of degree two once
more. -/
theorem basisSolution_divisor (u : Fin N) (hu : b u = 1) (hdu : deg u = 0)
    (r : Fin N) (hdr : deg r = 2)
    (ρ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2))
    (hbr : b r = (toC (DirectSum.of _ 2 ρ) : HC))
    (δ : effectiveNumericalCurveClasses Y.structureMap → ℚ)
    (hδ : ∀ d, ∀ β ∈ representedStableMapHomologyClasses Y.over d,
      ((TopCat.of (ComplexPoint Y.over)).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ 2 ρ).hom
          ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
            (TopCat.of (ComplexPoint Y.over)) 2
            (HodgeAtoms.IntegralKronecker.homologyComparison
              (TopCat.of (ComplexPoint Y.over)) 2 β)) = δ d)
    (hδ0 : δ 0 = 0) (t : Fin N)
    (d : effectiveNumericalCurveClasses Y.structureMap) (P : Fin N →₀ ℕ) (j : ℕ) :
    ((P r : ℂ) + 1) • basisSolution Y B cor b deg t (d, P + Finsupp.single r 1) j =
      (δ d : ℂ) • basisSolution Y B cor b deg t (d, P) j +
        if j = 0 then 0 else b r * basisSolution Y B cor b deg t (d, P) (j - 1) := by
  obtain - | k := j
  · rw [basisSolution_zero, ite_eq_right, smul_zero, ite_eq_left rfl, add_zero, basisSolution_zero]
    · split_ifs with h
      · rw [h.1, hδ0, Rat.cast_zero, zero_smul]
      · rw [smul_zero]
    · rintro ⟨-, h⟩
      have h1 := DFunLike.congr_fun h r
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.zero_apply] at h1
      omega
  rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
  by_cases hP : ∀ l, decide (deg l % 2 = 1) = true → P l ≤ 1
  · have hQ : P + Finsupp.single t 1 ≠ 0 := by
      intro h
      have h1 := DFunLike.congr_fun h t
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.zero_apply] at h1
      omega
    rw [solution_mixed Y b deg hb B cor hIn r (hdr ▸ even_two) t d P k hP,
      solution_divisor_class Y b deg B cor hIn u hu hdu r hdr ρ hbr d (δ d) (hδ d)
        (fun h => h ▸ hδ0) _ hQ k, smul_add, smul_comm, ← mul_smul_comm,
      basisSolution_unit_derivative Y b deg hb B cor hIn u hu hdu t d P (k + 1) hP,
      basisSolution_unit_derivative Y b deg hb B cor hIn u hu hdu t d P k hP]
  · push Not at hP
    obtain ⟨l, hl, hlt⟩ := hP
    rw [basisSolution_of_repeated Y b deg B cor t d P ⟨l, hl, hlt⟩,
      basisSolution_of_repeated Y b deg B cor t d P ⟨l, hl, hlt⟩,
      basisSolution_of_repeated Y b deg B cor t d _ ⟨l, hl, ?_⟩, smul_zero, smul_zero, mul_zero,
      add_zero]
    rw [Finsupp.add_apply]
    omega

end HodgeAtoms
