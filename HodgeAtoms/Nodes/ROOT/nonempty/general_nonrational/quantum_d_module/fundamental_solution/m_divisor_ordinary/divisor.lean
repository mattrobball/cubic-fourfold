module

public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.m_divisor_ordinary.delta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.m_divisor_ordinary.bulk_derivative_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.m_divisor_ordinary.bulk_derivative_string
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_swap
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.genuszero
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.product_relations
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_data
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
import Mathlib.Data.Finsupp.Weight

/-!
# The ordinary divisor equation for the genus-zero fundamental solution (Step B5)

Deduces the divisor equation for `genusZeroFundamentalSolution` from the string equation,
divisor equation, class-zero three-point values, and symmetry of the pairing for `cor`.
-/

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators

public noncomputable section

namespace HodgeAtoms

/-- The divisor equation for the ordinary genus-zero fundamental solution `M_Y` (Step B5),
stated for any degree-2 cohomology class `ξ` and pairing functional `E` satisfying the
descendant string, divisor, class-zero three-point, and pairing-symmetry hypotheses for `cor`. -/
theorem genusZeroFundamentalSolution_divisor_of_cor
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (odd : Fin N → Bool) (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of
        (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (ω : AmpleRealDivisorClass Y.scheme)
    (ξ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2))
    (E : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (hString : ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ)
        (xs : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
        d ≠ 0 ∨ 2 ≤ xs.length →
        cor d (k + 1) (1 :: xs) = cor d k xs ∧ cor d 0 (1 :: xs) = 0)
    (hDivisor : ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ)
        (xs : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
        d ≠ 0 ∨ 2 ≤ xs.length →
        ∀ y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
          cor d k (DirectSum.of
            (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 ξ :: xs) y =
            E d * cor d k xs y +
              (if k = 0 then 0 else cor d (k - 1) xs (DirectSum.of
                (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 ξ * y)))
    (hZero : (∀ (u v y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
        cor 0 0 [u, v] y = B (u * v) y) ∧
      (∀ (k : ℕ) (u v y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
        cor 0 (k + 1) [u, v] y = 0))
    (hCentral : ∀ (u v : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
        B (DirectSum.of
          (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 ξ * u) v =
          B u (DirectSum.of
            (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 ξ * v))
    (a : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap)
    (m : Fin N →₀ ℕ) (j : ℕ) :
    ∑ i : Fin N, b.repr (DirectSum.of
        (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 ξ) i •
      (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) i m : ℤ) : ℂ) •
        genusZeroFundamentalSolution B b odd cor (b a) (odd a) d (m + Finsupp.single i 1) (j + 1)) =
      E d • genusZeroFundamentalSolution B b odd cor (b a) (odd a) d m (j + 1) +
        DirectSum.of
          (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 ξ *
          genusZeroFundamentalSolution B b odd cor (b a) (odd a) d m j := by
  classical
  set X : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    DirectSum.of
      (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 ξ with hX_def
  set x : Fin N → ℂ := fun i => b.repr X i with hx_def
  have hx_deg : ∀ i : Fin N, x i ≠ 0 → deg i = 2 := by
    intro i hxi
    by_contra hne
    exact hxi (basis_coord_eq_zero_of_deg_ne b deg hb X 2 ⟨ξ, rfl⟩ i hne)
  have hx_odd : ∀ i : Fin N, x i ≠ 0 → odd i = false := by
    intro i hxi
    rw [hodd i, hx_deg i hxi]
    rfl
  by_cases hdm : d = 0 ∧ m = 0
  · -- Unstable case `(d, m) = (0, 0)`.
    obtain ⟨rfl, rfl⟩ := hdm
    have hsum_second :
        (∑ i : Fin N, x i • cor 0 j [b a, b i]) = cor 0 j [b a, X] := by
      suffices h : ∀ s : Finset (Fin N),
          (∑ i ∈ s, x i • cor 0 j [b a, b i]) = cor 0 j [b a, ∑ i ∈ s, x i • b i] by
        rw [h Finset.univ, b.sum_repr]
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have h0 : (0 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) =
            (0 : ℂ) • (0 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) := by simp
        have hsmul0 : cor 0 j [b a, (0 : ℂ) • (0 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)] =
            (0 : ℂ) • cor 0 j [b a, 0] :=
          ordinaryCor_smul_insert Y B cor hIn 0 j [b a] [] 0 0
        conv_rhs => rw [h0]
        rw [hsmul0, zero_smul]
      | @insert u s hu ih =>
        rw [Finset.sum_insert hu, Finset.sum_insert hu, ih]
        have hadd2 : cor 0 j [b a, x u • b u + ∑ i ∈ s, x i • b i] =
            cor 0 j [b a, x u • b u] + cor 0 j [b a, ∑ i ∈ s, x i • b i] :=
          ordinaryCor_add_insert Y B cor hIn 0 j [b a] [] (x u • b u) (∑ i ∈ s, x i • b i)
        have hsmul2 : cor 0 j [b a, x u • b u] = x u • cor 0 j [b a, b u] :=
          ordinaryCor_smul_insert Y B cor hIn 0 j [b a] [] (x u) (b u)
        rw [hadd2, hsmul2]
    have hLHS :
        (∑ i : Fin N, x i •
          (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) i 0 : ℤ) : ℂ) •
            genusZeroFundamentalSolution B b odd cor (b a) (odd a) 0
              (0 + Finsupp.single i 1) (j + 1))) =
        B.symm (cor 0 j [b a, X]) := by
      have hterm : ∀ i : Fin N,
          x i • (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) i 0 : ℤ) : ℂ) •
            genusZeroFundamentalSolution B b odd cor (b a) (odd a) 0
              (0 + Finsupp.single i 1) (j + 1)) =
            B.symm (x i • cor 0 j [b a, b i]) := by
        intro i
        by_cases hxi : x i = 0
        · simp [hxi]
        · have hoi : odd i = false := hx_odd i hxi
          have hsing_ne : Finsupp.single i (1 : ℕ) ≠ 0 :=
            Finsupp.single_ne_zero.mpr one_ne_zero
          have hcnt : (Finsupp.single i (1 : ℕ)).toMultiset.toList.countP odd = 0 := by
            have hlist : (Finsupp.single i (1 : ℕ)).toMultiset.toList = [i] := by
              rw [Finsupp.toMultiset_single]
              simp
            rw [hlist]
            simp [hoi]
          rw [fourierLeftBulkCoefficient_zero, Int.cast_one, one_smul, zero_add,
            genusZeroFundamentalSolution_succ B b odd cor (b a) (odd a) 0 (Finsupp.single i 1) j,
            ite_eq_right (fun h => hsing_ne h.2), hcnt, ite_self, pow_zero, one_smul,
            descendantBulkCoefficient_single, List.map_cons, List.map_nil, map_smul]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), ← map_sum, hsum_second]
    rw [hLHS]
    cases j with
    | zero =>
      have hcor0 : cor 0 0 [b a, X] = B (b a * X) := by
        apply LinearMap.ext
        intro y
        exact hZero.1 (b a) X y
      rw [hcor0, LinearEquiv.symm_apply_apply,
        genusZeroFundamentalSolution_succ B b odd cor (b a) (odd a) 0 0 0,
        ite_eq_left ⟨rfl, rfl⟩, smul_zero, zero_add,
        genusZeroFundamentalSolution_zero B b odd cor (b a) (odd a) 0 0,
        ite_eq_left ⟨rfl, rfl⟩]
      exact (ordinaryCohomologyRing_commute_of_even (ComplexPoint Y.over) even_two ξ (b a)).eq
    | succ k =>
      have hcor0 : cor 0 (k + 1) [b a, X] = 0 := by
        apply LinearMap.ext
        intro y
        exact hZero.2 k (b a) X y
      rw [hcor0, map_zero,
        genusZeroFundamentalSolution_succ B b odd cor (b a) (odd a) 0 0 (k + 1),
        ite_eq_left ⟨rfl, rfl⟩,
        genusZeroFundamentalSolution_succ B b odd cor (b a) (odd a) 0 0 k,
        ite_eq_left ⟨rfl, rfl⟩, smul_zero, mul_zero, add_zero]
  · -- Stable case `(d, m) ≠ (0, 0)`.
    have hadd : ∀ (d' : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ)
        (u v : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
        (xs : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
        cor d' k ((u + v) :: xs) = cor d' k (u :: xs) + cor d' k (v :: xs) :=
      fun d' k u v xs => ordinaryCor_add_insert Y B cor hIn d' k [] xs u v
    have hsmul : ∀ (d' : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ)
        (p : ℂ) (u : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
        (xs : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
        cor d' k ((p • u) :: xs) = p • cor d' k (u :: xs) :=
      fun d' k p u xs => ordinaryCor_smul_insert Y B cor hIn d' k [] xs p u
    have hma_ne : m + Finsupp.single a 1 ≠ 0 := by
      intro h0
      have ha := DFunLike.congr_fun h0 a
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.zero_apply] at ha
      omega
    -- Step 1: swap `i` and `a` via B4, then reassemble `∑ i, x i • b i = X`.
    have hLHS1 :
        (∑ i : Fin N, x i •
          (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) i m : ℤ) : ℂ) •
            genusZeroFundamentalSolution B b odd cor (b a) (odd a) d
              (m + Finsupp.single i 1) (j + 1))) =
        (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) a m : ℤ) : ℂ) •
          genusZeroFundamentalSolution B b odd cor X false d
            (m + Finsupp.single a 1) (j + 1)) := by
      have hterm : ∀ i : Fin N,
          x i • (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) i m : ℤ) : ℂ) •
            genusZeroFundamentalSolution B b odd cor (b a) (odd a) d
              (m + Finsupp.single i 1) (j + 1)) =
            (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) a m : ℤ) : ℂ) •
              genusZeroFundamentalSolution B b odd cor (x i • b i) false d
                (m + Finsupp.single a 1) (j + 1)) := by
        intro i
        rw [genusZeroFundamentalSolution_smul B b odd cor hsmul]
        by_cases hxi : x i = 0
        · simp [hxi]
        · have hoi : odd i = false := hx_odd i hxi
          have hsym := genusZeroFundamentalSolution_bulk_derivative_symm Y b deg odd hodd hb
            B cor hIn ω i a d m j
          simp only [hoi, Bool.false_eq_true, false_and, ↓reduceIte, pow_zero, one_smul] at hsym
          rw [hsym, smul_comm]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.smul_sum,
        ← genusZeroFundamentalSolution_sum B b odd cor hadd hsmul, b.sum_repr]
    -- Step 2: expand `M_X d (m + e_a) (j + 1)` and apply `hDivisor` to every word.
    rw [hLHS1, genusZeroFundamentalSolution_succ B b odd cor X false d (m + Finsupp.single a 1) j,
      ite_eq_right (fun h => hma_ne h.2)]
    simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, one_smul]
    have hdbc_smul : ∀ (c : ℂ)
        (ev : List (Fin N) → Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
        descendantBulkCoefficient odd (m + Finsupp.single a 1) (fun word => c • ev word) =
          c • descendantBulkCoefficient odd (m + Finsupp.single a 1) ev := by
      intro c ev
      exact (descendantBulkCoefficient_map
        ((c • LinearMap.id (R := ℂ)
            (M := Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))).restrictScalars ℚ)
        odd (m + Finsupp.single a 1) ev).symm
    have hdbc_div :
        descendantBulkCoefficient odd (m + Finsupp.single a 1)
            (fun word => cor d j (X :: word.map (⇑b))) =
          E d • descendantBulkCoefficient odd (m + Finsupp.single a 1)
              (fun word => cor d j (word.map (⇑b))) +
            (if j = 0 then 0 else
              (descendantBulkCoefficient odd (m + Finsupp.single a 1)
                (fun word => cor d (j - 1) (word.map (⇑b)))).comp (LinearMap.mulLeft ℂ X)) := by
      have hcongr :
          descendantBulkCoefficient odd (m + Finsupp.single a 1)
              (fun word => cor d j (X :: word.map (⇑b))) =
            descendantBulkCoefficient odd (m + Finsupp.single a 1)
              (fun word =>
                E d • cor d j (word.map (⇑b)) +
                  (if j = 0 then 0 else
                    (cor d (j - 1) (word.map (⇑b))).comp (LinearMap.mulLeft ℂ X))) := by
        apply descendantBulkCoefficient_congr
        intro word hlen
        have hdeg : (m + Finsupp.single a 1).degree = m.degree + 1 := by
          rw [map_add, Finsupp.degree_single]
        have hst : d ≠ 0 ∨ 2 ≤ (word.map (⇑b)).length := by
          by_cases hd0 : d = 0
          · right
            have hm0 : m ≠ 0 := fun hm => hdm ⟨hd0, hm⟩
            have hmdeg : m.degree ≠ 0 := fun h0 => hm0 ((Finsupp.degree_eq_zero_iff m).mp h0)
            rw [List.length_map, hlen, hdeg]
            omega
          · exact Or.inl hd0
        apply LinearMap.ext
        intro y
        have hdiv := hDivisor d j (word.map (⇑b)) hst y
        by_cases hj : j = 0
        · simp only [hj, ↓reduceIte, add_zero, LinearMap.smul_apply, smul_eq_mul] at hdiv ⊢
          exact hdiv
        · simp only [hj, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            LinearMap.comp_apply, LinearMap.mulLeft_apply] at hdiv ⊢
          exact hdiv
      rw [hcongr, descendantBulkCoefficient_add, hdbc_smul]
      congr 1
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte]
        exact descendantBulkCoefficient_zero odd (m + Finsupp.single a 1)
      · simp only [hj, ↓reduceIte]
        let f : Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →ₗ[ℚ]
            Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
          { toFun := fun G => G.comp (LinearMap.mulLeft ℂ X)
            map_add' := fun G₁ G₂ => by
              apply LinearMap.ext; intro y; simp
            map_smul' := fun r G => by
              apply LinearMap.ext; intro y; simp }
        exact (descendantBulkCoefficient_map f odd (m + Finsupp.single a 1)
          (fun word => cor d (j - 1) (word.map (⇑b)))).symm
    -- Step 3: apply `B.symm`, `pairing_symm_comp_mulLeft`, and B4' to both terms.
    rw [hdbc_div, map_add, map_smul, smul_add, smul_comm _ (E d),
      genusZeroFundamentalSolution_bulk_derivative_string Y b deg odd hodd hb B cor hIn ω
        hString hZero.1 a d m j hdm]
    congr 1
    cases j with
    | zero =>
      simp only [↓reduceIte, map_zero, smul_zero,
        genusZeroFundamentalSolution_zero B b odd cor (b a) (odd a) d m,
        ite_eq_right hdm, mul_zero]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [pairing_symm_comp_mulLeft B X hCentral, ← mul_smul_comm,
        genusZeroFundamentalSolution_bulk_derivative_string Y b deg odd hodd hb B cor hIn ω
          hString hZero.1 a d m k hdm]

end HodgeAtoms
