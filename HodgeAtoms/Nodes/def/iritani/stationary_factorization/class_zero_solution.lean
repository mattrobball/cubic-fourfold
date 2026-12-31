module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.def.iritani.stationary_factorization.solution_link
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import HodgeAtoms.Nodes.def.iritani.stationary_factorization.solution_relations
import HodgeAtoms.Nodes.def.iritani.stationary_factorization.product_relations
import HodgeAtoms.Nodes.def.iritani.stationary_factorization.cor_degree_zero_many
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.def.iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.quantum
import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.quantum.api
import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.value_reduction
import HodgeAtoms.Nodes.def.iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.ample
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.monotone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.effective_curve_antidiagonal_zero

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped Classical DirectSum

namespace HodgeAtoms

/-- In numerical curve class zero, the fundamental solution on a monomial supported on
even-degree basis classes is the exponential coefficient. -/
theorem basisSolution_class_zero_even
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (hb : ∀ a : Fin N,
      ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg a)),
        b a = DirectSum.of
          (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (deg a) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (P : Fin N →₀ ℕ) (hP : ∀ i ∈ P.support, Even (deg i)) (t : Fin N) (j : ℕ) :
    basisSolution Y B cor b deg t (0, P) j =
      if j = P.degree then
        ((P.prod fun _ n => n.factorial : ℕ) : ℂ)⁻¹ •
          (((P.toMultiset.sort (· ≤ ·)).map b).prod * b t)
      else 0 := by
  classical
  have hmain : ∀ m : ℕ, ∀ (P : Fin N →₀ ℕ), P.degree = m →
      (∀ i ∈ P.support, Even (deg i)) → ∀ (t : Fin N) (j : ℕ),
        basisSolution Y B cor b deg t (0, P) j =
          if j = P.degree then
            ((P.prod fun _ n => n.factorial : ℕ) : ℂ)⁻¹ •
              (((P.toMultiset.sort (· ≤ ·)).map b).prod * b t)
          else 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro P hPdeg hPeven t j
      by_cases hP0 : P = 0
      · subst P
        have hdeg0 : (0 : Fin N →₀ ℕ).degree = 0 := by simp
        rw [basisSolution_zero_zero, hdeg0]
        by_cases hj : j = 0
        · subst hj
          simp
        · simp [hj]
      · obtain - | j' := j
        · rw [basisSolution_zero]
          have hdegne : P.degree ≠ 0 := fun h => hP0 ((Finsupp.degree_eq_zero_iff P).mp h)
          rw [ite_eq_right (by simp [hP0])]
          rw [ite_eq_right (Ne.symm hdegne)]
        · obtain ⟨i, hi⟩ : ∃ i : Fin N, P i ≠ 0 := by
            by_contra hno
            push Not at hno
            apply hP0
            ext x
            exact hno x
          have hi_mem : i ∈ P.support := Finsupp.mem_support_iff.mpr hi
          have hiEven : Even (deg i) := hPeven i hi_mem
          have hi_pos : 1 ≤ P i := Nat.one_le_iff_ne_zero.mpr hi
          let Q : Fin N →₀ ℕ := P - Finsupp.single i 1
          have hQP : Q + Finsupp.single i 1 = P := by
            ext x
            by_cases hx : x = i
            · subst hx
              simp [Q, Nat.sub_add_cancel hi_pos]
            · simp [Q, hx]
          have hPi : P i = Q i + 1 := by
            have := DFunLike.congr_fun hQP i
            simpa [Finsupp.single_eq_same] using this.symm
          have hP_Q : ∀ x : Fin N, x ≠ i → P x = Q x := by
            intro x hx
            have := DFunLike.congr_fun hQP x
            simp [Finsupp.single_eq_of_ne hx] at this
            exact this.symm
          have hQsub : Q.support ⊆ P.support := by
            intro x hx
            rw [Finsupp.mem_support_iff] at hx ⊢
            rw [← hQP, Finsupp.add_apply]
            exact Nat.ne_of_gt
              (lt_of_lt_of_le (Nat.pos_of_ne_zero hx) (Nat.le_add_right (Q x) _))
          have hQeven : ∀ x ∈ Q.support, Even (deg x) := fun x hx => hPeven x (hQsub hx)
          have hPdeg_succ : P.degree = Q.degree + 1 := by
            have h := map_add (Finsupp.degree : (Fin N →₀ ℕ) →+ ℕ) Q
              (Finsupp.single i 1)
            rw [hQP, Finsupp.degree_single] at h
            exact h
          have hQlt : Q.degree < m := by omega
          have hQcond : ∀ l : Fin N, decide (deg l % 2 = 1) = true → Q l ≤ 1 := by
            intro l hl
            have hnot : l ∉ Q.support := by
              intro hmem
              have hodd : Odd (deg l) := Nat.odd_iff.mpr (of_decide_eq_true hl)
              exact (Nat.not_odd_iff_even.mpr (hQeven l hmem)) hodd
            rw [Finsupp.notMem_support_iff] at hnot
            omega
          obtain ⟨ω⟩ := smoothProjectiveComplexVariety_exists_ample Y
          letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
            effectiveCurveAntidiagonal Y.structureMap ω
          have hqde0 := bulkQDEOrdinaryTangentExpansion Y b deg hb B cor hIn ω i t 0 Q j'
            hQcond
          have hqde' :
              ((fourierLeftBulkCoefficient
                  (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i Q : ℤ) : ℂ) •
                basisSolution Y B cor b deg t (0, P) (j' + 1) =
              ∑ dd ∈ Finset.antidiagonal (0 : effectiveNumericalCurveClasses Y.structureMap),
                ∑ PP ∈ Finset.antidiagonal Q,
                  (((bulkKoszulSign
                      (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0)
                      ((PP.1.toMultiset.sort (· ≤ ·) ++
                        PP.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) •
                    ∑ o : Fin N,
                      (b.repr (bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor
                          (b i) (decide (deg i % 2 = 1)) (b t) dd.1 PP.1)) o •
                        basisSolution Y B cor b deg o (dd.2, PP.2) j') := by
            rw [← hQP]
            simp only [basisSolution_def]
            exact hqde0
          have hfac :
              ((fourierLeftBulkCoefficient
                  (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i Q : ℤ) : ℂ) =
                (Q i : ℂ) + 1 := by
            have hi' : ¬ Odd (if decide (deg i % 2 = 1) then (1 : ℤ) else 0) := by
              rw [odd_parityLabel]
              exact Nat.not_odd_iff_even.mpr hiEven
            rw [fourierLeftBulkCoefficient_of_not_repeated]
            · rw [ite_eq_right hi', pow_zero, one_mul]
              push_cast
              rfl
            · rintro ⟨l, hl, hlt⟩
              have hli : l ≠ i := by
                intro hli
                subst hli
                exact hi' hl
              have hQl : Q l = 0 := by
                by_contra hne
                have hmem : l ∈ Q.support := Finsupp.mem_support_iff.mpr hne
                have hodd : Odd (deg l) := (odd_parityLabel (deg l)).mp hl
                exact (Nat.not_odd_iff_even.mpr (hQeven l hmem)) hodd
              rw [hQl, Finsupp.single_eq_of_ne hli, add_zero] at hlt
              omega
          have hbulk_zero : ∀ (mm : Fin N →₀ ℕ), mm ≠ 0 →
              bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor
                (b i) (decide (deg i % 2 = 1)) (b t) 0 mm = 0 := by
            intro mm hmm
            rw [bulkProdOrd_def]
            have hcongr : descendantBulkCoefficient (fun k => decide (deg k % 2 = 1)) mm
                (fun word => cor 0 0 (b i :: (gradedSign
                    (fun k => Odd k ∧ Odd (TauCeti.oddDegree
                      (fun t => if decide (deg t % 2 = 1) then (1 : ZMod 2) else 0) mm))
                    (b t) : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map b))
                = descendantBulkCoefficient (fun k => decide (deg k % 2 = 1)) mm
                    (fun _ => 0) := by
              refine descendantBulkCoefficient_congr _ mm _ _ ?_
              intro word hword
              have hwpos : 0 < word.length := by
                rw [hword]
                exact Nat.pos_iff_ne_zero.mpr
                  (fun h => hmm ((Finsupp.degree_eq_zero_iff mm).mp h))
              have hlen : 2 < (b i :: (gradedSign
                  (fun k => Odd k ∧ Odd (TauCeti.oddDegree
                    (fun t => if decide (deg t % 2 = 1) then (1 : ZMod 2) else 0) mm))
                  (b t) : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ::
                    word.map b).length := by
                simp only [List.length_cons, List.length_map]
                omega
              exact cor_class_zero_of_two_lt Y B cor hIn _ hlen
            rw [hcongr, descendantBulkCoefficient_zero, map_zero, smul_zero]
          have hsign0 : bulkKoszulSign
              (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0)
              (((0 : Fin N →₀ ℕ).toMultiset.sort (· ≤ ·) ++
                Q.toMultiset.sort (· ≤ ·)).get) = 1 := by
            have hlist : ((0 : Fin N →₀ ℕ).toMultiset.sort (· ≤ ·) ++
                Q.toMultiset.sort (· ≤ ·)) = Q.toMultiset.sort (· ≤ ·) := by
              rw [Finsupp.toMultiset_zero]
              simp
            rw [hlist]
            exact bulkKoszulSign_of_monotone
              (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0)
              ((Q.toMultiset.sort (fun a b => a ≤ b)).get)
              (List.pairwise_iff_get.mp
                (Multiset.pairwise_sort Q.toMultiset (fun a b => a ≤ b)))
          have hsumPP :
              (∑ PP ∈ Finset.antidiagonal Q,
                (((bulkKoszulSign
                    (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0)
                    ((PP.1.toMultiset.sort (· ≤ ·) ++
                      PP.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) •
                  ∑ o : Fin N,
                    (b.repr (bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor
                        (b i) (decide (deg i % 2 = 1)) (b t) 0 PP.1)) o •
                      basisSolution Y B cor b deg o (0, PP.2) j'))
                = ∑ o : Fin N,
                    (b.repr (b i * b t)) o •
                      basisSolution Y B cor b deg o (0, Q) j' := by
            rw [Finset.sum_eq_single (0, Q)]
            · dsimp only
              rw [hsign0, Int.cast_one, one_smul]
              rw [bulkProdOrd_zero Y b deg hb B cor hIn i t]
            · intro PP hPP hne
              have hPPsum : PP.1 + PP.2 = Q := Finset.mem_antidiagonal.mp hPP
              have hPP1 : PP.1 ≠ 0 := by
                intro h0
                apply hne
                have h2 : PP.2 = Q := by rw [← hPPsum, h0, zero_add]
                exact Prod.ext h0 h2
              rw [hbulk_zero PP.1 hPP1]
              simp
            · intro hnot
              exact absurd (Finset.mem_antidiagonal.mpr (zero_add Q)) hnot
          have hRHS :
              (∑ o : Fin N,
                (b.repr (b i * b t)) o •
                  basisSolution Y B cor b deg o (0, Q) j') =
                if j' = Q.degree then
                  (((Q.prod fun _ n => n.factorial : ℕ) : ℂ)⁻¹ •
                    ((((Q.toMultiset.sort (· ≤ ·)).map b).prod) * (b i * b t)))
                else 0 := by
            by_cases hjQ : j' = Q.degree
            · rw [ite_eq_left hjQ]
              have hIH : ∀ o : Fin N,
                  basisSolution Y B cor b deg o (0, Q) j' =
                    ((Q.prod fun _ n => n.factorial : ℕ) : ℂ)⁻¹ •
                      (((Q.toMultiset.sort (· ≤ ·)).map b).prod * b o) := by
                intro o
                have ho := ih Q.degree hQlt Q rfl hQeven o j'
                rw [ho, ite_eq_left hjQ]
              calc
                (∑ o : Fin N,
                  (b.repr (b i * b t)) o •
                    basisSolution Y B cor b deg o (0, Q) j')
                    = ∑ o : Fin N,
                        (b.repr (b i * b t)) o •
                          (((Q.prod fun _ n => n.factorial : ℕ) : ℂ)⁻¹ •
                            (((Q.toMultiset.sort (· ≤ ·)).map b).prod * b o)) := by
                      refine Finset.sum_congr rfl fun o _ => ?_
                      rw [hIH o]
                _ = (((Q.prod fun _ n => n.factorial : ℕ) : ℂ)⁻¹) •
                      ∑ o : Fin N,
                        (b.repr (b i * b t)) o •
                          (((Q.toMultiset.sort (· ≤ ·)).map b).prod * b o) := by
                      rw [Finset.smul_sum]
                      refine Finset.sum_congr rfl fun o _ => ?_
                      exact smul_comm _ _ _
                _ = (((Q.prod fun _ n => n.factorial : ℕ) : ℂ)⁻¹) •
                      ((((Q.toMultiset.sort (· ≤ ·)).map b).prod) *
                        ∑ o : Fin N, (b.repr (b i * b t)) o • b o) := by
                      congr 1
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun o _ => ?_
                      rw [mul_smul_comm]
                _ = (((Q.prod fun _ n => n.factorial : ℕ) : ℂ)⁻¹) •
                      ((((Q.toMultiset.sort (· ≤ ·)).map b).prod) * (b i * b t)) := by
                      rw [b.sum_repr]
            · rw [ite_eq_right hjQ]
              refine Finset.sum_eq_zero fun o _ => ?_
              have ho := ih Q.degree hQlt Q rfl hQeven o j'
              rw [ho, ite_eq_right hjQ, smul_zero]
          have hstep :
              ((Q i : ℂ) + 1) • basisSolution Y B cor b deg t (0, P) (j' + 1) =
                if j' = Q.degree then
                  (((Q.prod fun _ n => n.factorial : ℕ) : ℂ)⁻¹ •
                    ((((Q.toMultiset.sort (· ≤ ·)).map b).prod) * (b i * b t)))
                else 0 := by
            rw [← hfac, hqde']
            rw [effectiveCurveAntidiagonal_zero Y.structureMap ω]
            rw [Finset.sum_singleton]
            dsimp only
            rw [hsumPP]
            exact hRHS
          have hPfact_nat : P.prod (fun _ n => n.factorial) =
              (Q i + 1) * Q.prod (fun _ n => n.factorial) := by
            let f : Fin N → ℕ → ℕ := fun _ n => n.factorial
            have hf0 : ∀ x : Fin N, f x 0 = 1 := fun x => Nat.factorial_zero
            have hsubP : P.support ⊆ insert i Q.support := by
              intro x hx
              by_cases hxi : x = i
              · rw [hxi]
                exact Finset.mem_insert_self _ _
              · refine Finset.mem_insert_of_mem ?_
                rw [Finsupp.mem_support_iff] at hx ⊢
                rwa [← hP_Q x hxi]
            have hsubQ : Q.support ⊆ insert i Q.support := by
              intro x hx
              exact Finset.mem_insert_of_mem hx
            have hPprod : P.prod f = ∏ x ∈ insert i Q.support, f x (P x) :=
              Finsupp.prod_of_support_subset P hsubP f (fun x _ => hf0 x)
            have hQprod : Q.prod f = ∏ x ∈ insert i Q.support, f x (Q x) :=
              Finsupp.prod_of_support_subset Q hsubQ f (fun x _ => hf0 x)
            have hrest :
                ∏ x ∈ (insert i Q.support).erase i, f x (P x) =
                  ∏ x ∈ (insert i Q.support).erase i, f x (Q x) := by
              refine Finset.prod_congr rfl fun x hx => ?_
              have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
              rw [hP_Q x hxi]
            have hfactorP := Finset.mul_prod_erase (s := insert i Q.support)
              (f := fun x => f x (P x)) (a := i)
              (Finset.mem_insert_self i Q.support)
            have hfactorQ := Finset.mul_prod_erase (s := insert i Q.support)
              (f := fun x => f x (Q x)) (a := i)
              (Finset.mem_insert_self i Q.support)
            calc
              P.prod f = ∏ x ∈ insert i Q.support, f x (P x) := hPprod
              _ = f i (P i) * ∏ x ∈ (insert i Q.support).erase i, f x (P x) :=
                    hfactorP.symm
              _ = f i (P i) * ∏ x ∈ (insert i Q.support).erase i, f x (Q x) := by
                    rw [hrest]
              _ = f i (Q i + 1) * ∏ x ∈ (insert i Q.support).erase i, f x (Q x) := by
                    rw [hPi]
              _ = (Q i + 1) * (f i (Q i) *
                    ∏ x ∈ (insert i Q.support).erase i, f x (Q x)) := by
                    have hf : f i (Q i + 1) = (Q i + 1) * f i (Q i) := by
                      simp only [f, Nat.factorial_succ]
                    rw [hf, mul_assoc]
              _ = (Q i + 1) * Q.prod f := by
                    rw [show f i (Q i) *
                        ∏ x ∈ (insert i Q.support).erase i, f x (Q x) =
                          Q.prod f by rw [hfactorQ, ← hQprod]]
          have hPfactC :
              ((P.prod fun _ n => n.factorial : ℕ) : ℂ) =
                ((Q i : ℂ) + 1) * ((Q.prod fun _ n => n.factorial : ℕ) : ℂ) := by
            rw [show P.prod (fun _ n => n.factorial) =
                (Q i + 1) * Q.prod (fun _ n => n.factorial) from hPfact_nat]
            push_cast
            ring
          have hcomm_b : ∀ (a c : Fin N), Even (deg a) → Even (deg c) →
              Commute (b a) (b c) := by
            intro a c ha hc
            obtain ⟨x, hx⟩ := hb a
            have h := ordinaryCohomologyRing_commute_of_even (ComplexPoint Y.over) ha x (b c)
            rw [← hx] at h
            exact h.symm
          have hperm : List.Perm (Q.toMultiset.sort (· ≤ ·) ++ [i])
              (P.toMultiset.sort (· ≤ ·)) := by
            rw [← Multiset.coe_eq_coe]
            rw [← Multiset.coe_add]
            simp only [Multiset.sort_eq, Multiset.coe_singleton]
            rw [← hQP, Finsupp.toMultiset_add, Finsupp.toMultiset_single]
            simp
          have hcomm_list :
              ((Q.toMultiset.sort (· ≤ ·) ++ [i]).map b).Pairwise Commute := by
            rw [List.map_append, List.pairwise_append]
            refine ⟨?_, ?_, ?_⟩
            · rw [List.pairwise_map]
              refine List.pairwise_iff_get.mpr ?_
              intro p q hpq
              have hpQ : (Q.toMultiset.sort (· ≤ ·)).get p ∈ Q.support := by
                have h1 : (Q.toMultiset.sort (· ≤ ·)).get p ∈
                    ((Q.toMultiset.sort (· ≤ ·) : List (Fin N)) : Multiset (Fin N)) :=
                  Multiset.mem_coe.mpr (List.get_mem _ p)
                rw [Multiset.sort_eq] at h1
                exact (Finsupp.mem_toMultiset Q _).mp h1
              have hqQ : (Q.toMultiset.sort (· ≤ ·)).get q ∈ Q.support := by
                have h1 : (Q.toMultiset.sort (· ≤ ·)).get q ∈
                    ((Q.toMultiset.sort (· ≤ ·) : List (Fin N)) : Multiset (Fin N)) :=
                  Multiset.mem_coe.mpr (List.get_mem _ q)
                rw [Multiset.sort_eq] at h1
                exact (Finsupp.mem_toMultiset Q _).mp h1
              exact hcomm_b _ _ (hQeven _ hpQ) (hQeven _ hqQ)
            · simp
            · intro x hx y hy
              rw [List.mem_map] at hx hy
              obtain ⟨a, ha, rfl⟩ := hx
              obtain ⟨c, hc, rfl⟩ := hy
              have hci : c = i := by simpa using hc
              rw [hci]
              have haQ : a ∈ Q.support := by
                have h1 : a ∈
                    ((Q.toMultiset.sort (· ≤ ·) : List (Fin N)) : Multiset (Fin N)) :=
                  Multiset.mem_coe.mpr ha
                rw [Multiset.sort_eq] at h1
                exact (Finsupp.mem_toMultiset Q _).mp h1
              exact hcomm_b a i (hQeven a haQ) hiEven
          have hperm_prod :
              (((Q.toMultiset.sort (· ≤ ·) ++ [i]).map b).prod) =
                (((P.toMultiset.sort (· ≤ ·)).map b).prod) :=
            List.Perm.prod_eq' (hperm.map b) hcomm_list
          have hprodP :
              (((P.toMultiset.sort (· ≤ ·)).map b).prod) =
                ((((Q.toMultiset.sort (· ≤ ·)).map b).prod) * b i) := by
            rw [← hperm_prod]
            rw [List.map_append, List.prod_append]
            simp
          have hprodP_mul :
              (((P.toMultiset.sort (· ≤ ·)).map b).prod) * b t =
                ((((Q.toMultiset.sort (· ≤ ·)).map b).prod) * (b i * b t)) := by
            rw [hprodP, mul_assoc]
          have ha_ne : ((Q i : ℂ) + 1) ≠ 0 := by
            have hcast : ((Q i : ℂ) + 1) = ((Q i + 1 : ℕ) : ℂ) := by
              push_cast
              ring
            rw [hcast]
            exact_mod_cast Nat.succ_ne_zero (Q i)
          by_cases hjQ : j' = Q.degree
          · have hjP : j' + 1 = P.degree := by omega
            rw [ite_eq_left hjP]
            have hS_eq : basisSolution Y B cor b deg t (0, P) (j' + 1) =
                ((Q i : ℂ) + 1)⁻¹ •
                  ((((Q.prod fun _ n => n.factorial : ℕ) : ℂ)⁻¹) •
                    ((((Q.toMultiset.sort (· ≤ ·)).map b).prod) * (b i * b t))) := by
              have h := congrArg (fun x => ((Q i : ℂ) + 1)⁻¹ • x) hstep
              rw [ite_eq_left hjQ] at h
              have hL : ((Q i : ℂ) + 1)⁻¹ •
                  (((Q i : ℂ) + 1) • basisSolution Y B cor b deg t (0, P) (j' + 1)) =
                    basisSolution Y B cor b deg t (0, P) (j' + 1) := by
                rw [smul_smul, inv_mul_cancel₀ ha_ne, one_smul]
              exact hL.symm.trans h
            rw [hS_eq, hprodP_mul, hPfactC]
            rw [smul_smul]
            rw [mul_inv]
          · have hjP : j' + 1 ≠ P.degree := by omega
            rw [ite_eq_right hjP]
            have h := congrArg (fun x => ((Q i : ℂ) + 1)⁻¹ • x) hstep
            rw [ite_eq_right hjQ, smul_zero] at h
            simpa [smul_smul, inv_mul_cancel₀ ha_ne] using h
  exact hmain P.degree P rfl hP t j

end HodgeAtoms
