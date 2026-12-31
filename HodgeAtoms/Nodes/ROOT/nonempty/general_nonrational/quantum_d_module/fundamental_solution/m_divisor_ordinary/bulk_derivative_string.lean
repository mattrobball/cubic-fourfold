module

public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.m_divisor_ordinary.delta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_swap
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.linear
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.genuszero
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.product_relations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Finsupp.Weight

/-!
# Bulk derivative identity from the string equation (Step B4')

Using the string equation for `cor`, the degree-zero three-point value, and the ordinary bulk
quantum differential equation, the left bulk derivative of the unmarked correlator bulk
coefficient recovers `M_a d m (j + 1)` whenever `(d, m) ≠ (0, 0)`.
-/

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators

public noncomputable section

namespace HodgeAtoms

/-- For `(d, m) ≠ (0, 0)`, the `a`-th left Fourier bulk coefficient times the dual of the
`(m + e_a)` bulk coefficient of `cor d j` equals the level-`(j + 1)` ordinary fundamental
solution coefficient `M_a d m (j + 1)`, given the string equation and the class-zero
three-point pairing identity for `cor`. -/
theorem genusZeroFundamentalSolution_bulk_derivative_string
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
    (hString : ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ)
        (xs : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
        d ≠ 0 ∨ 2 ≤ xs.length →
        cor d (k + 1) (1 :: xs) = cor d k xs ∧ cor d 0 (1 :: xs) = 0)
    (hZero0 : ∀ (u v y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
        cor 0 0 [u, v] y = B (u * v) y)
    (a : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap)
    (m : Fin N →₀ ℕ) (j : ℕ) (hdm : ¬ (d = 0 ∧ m = 0)) :
    (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) a m : ℤ) : ℂ) •
      B.symm (descendantBulkCoefficient odd (m + Finsupp.single a 1)
        (fun word => cor d j (word.map (⇑b))))) =
      genusZeroFundamentalSolution B b odd cor (b a) (odd a) d m (j + 1) := by
  classical
  let : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  by_cases hsq : ∀ i : Fin N, odd i = true → m i ≤ 1
  · have hadd : ∀ (d' : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ)
        (x y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
        (xs : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
        cor d' k ((x + y) :: xs) = cor d' k (x :: xs) + cor d' k (y :: xs) :=
      fun d' k x y xs => ordinaryCor_add_insert Y B cor hIn d' k [] xs x y
    have hsmul : ∀ (d' : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ)
        (p : ℂ) (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
        (xs : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
        cor d' k ((p • x) :: xs) = p • cor d' k (x :: xs) :=
      fun d' k p x xs => ordinaryCor_smul_insert Y B cor hIn d' k [] xs p x
    have hma_ne : m + Finsupp.single a 1 ≠ 0 := by
      intro h0
      have ha := DFunLike.congr_fun h0 a
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.zero_apply] at ha
      omega
    -- Step 1: rewrite the unmarked bulk coefficient as `M_1 d (m + e_a) (j + 2)` via `hString`.
    have hM1 :
        B.symm (descendantBulkCoefficient odd (m + Finsupp.single a 1)
          (fun word => cor d j (word.map (⇑b)))) =
        genusZeroFundamentalSolution B b odd cor 1 false d (m + Finsupp.single a 1) (j + 2) := by
      rw [genusZeroFundamentalSolution_succ B b odd cor 1 false d (m + Finsupp.single a 1) (j + 1),
        ite_eq_right (fun h => hma_ne h.2)]
      simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, one_smul]
      congr 1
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
      exact ((hString d j (word.map (⇑b)) hst).1).symm
    -- Step 2: expand `1 = ∑ t, c t • b t`, where every nonzero `c t` has `deg t = 0`.
    set c : Fin N → ℂ := fun t => b.repr 1 t with hc_def
    have hc_deg : ∀ t : Fin N, c t ≠ 0 → deg t = 0 := by
      intro t hct
      by_contra hne
      exact hct (basis_coord_eq_zero_of_deg_ne b deg hb 1 0
        ⟨TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Y.over)),
          one_ordinaryCohomologyRing (ComplexPoint Y.over)⟩ t hne)
    have hc_odd : ∀ t : Fin N, c t ≠ 0 → odd t = false := by
      intro t hct
      rw [hodd t, hc_deg t hct]
      rfl
    have hM1_expand :
        genusZeroFundamentalSolution B b odd cor 1 false d (m + Finsupp.single a 1) (j + 2) =
          ∑ t : Fin N, c t •
            genusZeroFundamentalSolution B b odd cor (b t) (odd t) d
              (m + Finsupp.single a 1) (j + 2) := by
      conv_lhs => rw [← b.sum_repr (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)]
      rw [genusZeroFundamentalSolution_sum B b odd cor hadd hsmul]
      apply Finset.sum_congr rfl
      intro t _
      rw [genusZeroFundamentalSolution_smul B b odd cor hsmul]
      by_cases hct : c t = 0
      · change c t • _ = c t • _
        rw [hct, zero_smul, zero_smul]
      · rw [hc_odd t hct]
    -- Step 3: apply `bulkQDEOrdinaryTRRBridge` to each basis summand and combine inside `T`.
    let prodOrd : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ → Bool →
        OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →
        effectiveNumericalCurveClasses Y.structureMap → (Fin N →₀ ℕ) →
        OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
      fun x xOdd y dd mm =>
        (((-1 : ℤ) ^ (if xOdd then TauCeti.oddDegree (fun u => if odd u then (1 : ZMod 2) else 0) mm
          else 0)) •
          B.symm (descendantBulkCoefficient odd mm (fun word =>
            cor dd 0 (x :: (gradedSign
                (fun k => Odd k ∧ Odd (TauCeti.oddDegree (fun u => if odd u then (1 : ZMod 2) else 0) mm))
                y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map (⇑b)))))
    let pOrd : Fin N → effectiveNumericalCurveClasses Y.structureMap →
        (Fin N →₀ ℕ) → ((Fin N × ℕ) →₀ ℂ) :=
      fun t dd mm => (b.repr (prodOrd (b a) (odd a) (b t) dd mm)).mapDomain
        (fun o : Fin N => ((o, 0) : Fin N × ℕ))
    have hLHS_T :
        (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) a m : ℤ) : ℂ) •
          B.symm (descendantBulkCoefficient odd (m + Finsupp.single a 1)
            (fun word => cor d j (word.map (⇑b))))) =
        fundamentalSolutionTangentCoefficient B b odd cor b odd
          (∑ t : Fin N, c t • pOrd t) d m (-((j + 1 : ℕ) : ℤ)) := by
      rw [hM1, hM1_expand, Finset.smul_sum, fundamentalSolutionTangentCoefficient_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [smul_comm, fundamentalSolutionTangentCoefficient_smul]
      congr 1
      exact bulkQDEOrdinaryTRRBridge Y b deg odd hodd hb B cor hIn ω a t d m (j + 1)
    -- Step 4: identify `∑ t, c t • pOrd t` as the delta input at `(0, 0)` with basis index `a`.
    have hdbc_sum : ∀ (mm : Fin N →₀ ℕ)
        (ev : Fin N → List (Fin N) → Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
        (∑ t : Fin N, descendantBulkCoefficient odd mm (ev t)) =
          descendantBulkCoefficient odd mm (fun word => ∑ t : Fin N, ev t word) := by
      intro mm ev
      suffices h : ∀ s : Finset (Fin N),
          (∑ t ∈ s, descendantBulkCoefficient odd mm (ev t)) =
            descendantBulkCoefficient odd mm (fun word => ∑ t ∈ s, ev t word) from h Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact (descendantBulkCoefficient_zero odd mm).symm
      | @insert x s hx ih =>
        simp only [Finset.sum_insert hx]
        rw [ih, ← descendantBulkCoefficient_add]
    have hcor_sum_first : ∀ (dd : effectiveNumericalCurveClasses Y.structureMap)
        (xs : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
        (∑ t : Fin N, c t • cor dd 0 (b t :: xs)) = cor dd 0 (1 :: xs) := by
      intro dd xs
      suffices h : ∀ s : Finset (Fin N),
          (∑ t ∈ s, c t • cor dd 0 (b t :: xs)) = cor dd 0 ((∑ t ∈ s, c t • b t) :: xs) by
        rw [h Finset.univ, b.sum_repr]
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have h0 : (0 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) =
            (0 : ℂ) • (0 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) := by simp
        conv_rhs => rw [h0]
        rw [hsmul, zero_smul]
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, hadd, hsmul]
    have hP_eq :
        (∑ t : Fin N, c t • pOrd t) =
          (fun dd mm => if dd = 0 ∧ mm = 0 then Finsupp.single (a, 0) (1 : ℂ) else 0) := by
      funext dd mm
      have hsum_apply :
          (∑ t : Fin N, c t • pOrd t) dd mm =
            (b.repr (∑ t : Fin N, c t • prodOrd (b a) (odd a) (b t) dd mm)).mapDomain
              (fun o : Fin N => ((o, 0) : Fin N × ℕ)) := by
        simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul,
          Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_smul, pOrd]
      rw [hsum_apply]
      have hdbc_smul : ∀ (r : ℂ)
          (ev : List (Fin N) → Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
          r • descendantBulkCoefficient odd mm ev =
            descendantBulkCoefficient odd mm (fun word => r • ev word) := by
        intro r ev
        exact descendantBulkCoefficient_map
          ((r • LinearMap.id (R := ℂ)
              (M := Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))).restrictScalars ℚ)
          odd mm ev
      set k := TauCeti.oddDegree (fun u => if odd u then (1 : ZMod 2) else 0) mm
      have hterm : ∀ t : Fin N,
          c t • prodOrd (b a) (odd a) (b t) dd mm =
            (((-1 : ℤ) ^ (if odd a = true then k else 0)) •
              B.symm (descendantBulkCoefficient odd mm (fun word =>
                c t • cor dd 0 (b t :: b a :: word.map (⇑b))))) := by
        intro t
        by_cases hct : c t = 0
        · simp [hct, descendantBulkCoefficient_zero]
        · have hdt : deg t = 0 := hc_deg t hct
          have hot : odd t = false := hc_odd t hct
          have hgs : (gradedSign (fun n => Odd n ∧ Odd k) (b t) :
              OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) = b t := by
            rw [gradedSign_basis Y b deg hb (fun n => Odd n ∧ Odd k) t, hdt]
            simp
          have hswap : (fun word : List (Fin N) =>
              cor dd 0 (b a :: b t :: word.map (⇑b))) =
              (fun word : List (Fin N) => cor dd 0 (b t :: b a :: word.map (⇑b))) := by
            funext word
            have hs := ordinaryCor_adjacent_swap Y b deg odd hodd hb B cor hIn dd [] a t word
            simpa [hot] using hs
          change c t • (((-1 : ℤ) ^ (if odd a = true then k else 0)) •
            B.symm (descendantBulkCoefficient odd mm (fun word =>
              cor dd 0 (b a :: (gradedSign (fun n => Odd n ∧ Odd k) (b t) :
                OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map (⇑b))))) = _
          rw [hgs, hswap, smul_comm, ← map_smul, hdbc_smul]
      have hsum_prod :
          (∑ t : Fin N, c t • prodOrd (b a) (odd a) (b t) dd mm) =
            (((-1 : ℤ) ^ (if odd a = true then k else 0)) •
              B.symm (descendantBulkCoefficient odd mm (fun word =>
                cor dd 0 (1 :: b a :: word.map (⇑b))))) := by
        rw [Finset.sum_congr rfl (fun t _ => hterm t), ← Finset.smul_sum, ← map_sum, hdbc_sum]
        congr 3
        funext word
        exact hcor_sum_first dd (b a :: word.map (⇑b))
      rw [hsum_prod]
      by_cases hddmm : dd = 0 ∧ mm = 0
      · obtain ⟨rfl, rfl⟩ := hddmm
        have hk0 : k = 0 := map_zero _
        rw [hk0, ite_self, pow_zero, one_zsmul, descendantBulkCoefficient_at_zero]
        conv_rhs =>
          rw [ite_eq_left (show (0 : effectiveNumericalCurveClasses Y.structureMap) = 0 ∧
            (0 : Fin N →₀ ℕ) = 0 from ⟨rfl, rfl⟩)]
        have hcor0 : cor 0 0 [1, b a] = B (b a) := by
          apply LinearMap.ext
          intro y
          rw [hZero0 1 (b a) y, one_mul]
        simp only [List.map_nil, hcor0, LinearEquiv.symm_apply_apply, b.repr_self,
          Finsupp.mapDomain_single]
      · conv_rhs => rw [ite_eq_right hddmm]
        have hdbc0 : descendantBulkCoefficient odd mm
            (fun word => cor dd 0 (1 :: b a :: word.map (⇑b))) = 0 := by
          rw [← descendantBulkCoefficient_zero odd mm]
          apply descendantBulkCoefficient_congr
          intro word hlen
          have hst : dd ≠ 0 ∨ 2 ≤ (b a :: word.map (⇑b)).length := by
            by_cases hdd : dd = 0
            · right
              have hmm : mm ≠ 0 := fun hm => hddmm ⟨hdd, hm⟩
              have hdeg : mm.degree ≠ 0 := fun h0 => hmm ((Finsupp.degree_eq_zero_iff mm).mp h0)
              simp only [List.length_cons, List.length_map, hlen]
              omega
            · exact Or.inl hdd
          exact (hString dd 0 (b a :: word.map (⇑b)) hst).2
        rw [hdbc0, map_zero, smul_zero, map_zero, Finsupp.mapDomain_zero]
    rw [hLHS_T, hP_eq]
    exact fundamentalSolutionTangentCoefficient_delta B b odd cor b odd a d m (j + 1) hsq
  · push Not at hsq
    obtain ⟨i, hi_odd, hi_gt⟩ := hsq
    have hFL0 : fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) a m = 0 := by
      apply fourierLeftBulkCoefficient_eq_zero_of_repeated_odd
      refine ⟨i, ?_, ?_⟩
      · simp [hi_odd]
      · omega
    rw [hFL0, Int.cast_zero, zero_smul]
    rw [genusZeroFundamentalSolution_succ B b odd cor (b a) (odd a) d m j, ite_eq_right hdm]
    have hdbc0 : descendantBulkCoefficient odd m
        (fun word => cor d j (b a :: word.map (⇑b))) = 0 :=
      descendantBulkCoefficient_of_repeated odd m _
        ⟨i, Finsupp.mem_support_iff.mpr (by omega), hi_odd, hi_gt⟩
    rw [hdbc0, map_zero, smul_zero]

end HodgeAtoms
