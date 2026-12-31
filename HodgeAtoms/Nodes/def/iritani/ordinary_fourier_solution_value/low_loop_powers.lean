module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cor_string_divisor
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.monotone.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.finsum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.exceptional_ray.linear_value
import Mathlib.Data.Multiset.Sort

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

private theorem toFinsupp_ne_zero_of_ne_nil {α : Type*} [DecidableEq α]
    (F : List α) (hF : F ≠ []) : Multiset.toFinsupp (F : Multiset α) ≠ 0 := by
  obtain ⟨y₀, hy₀⟩ := List.exists_mem_of_ne_nil _ hF
  intro h
  have hc : Multiset.toFinsupp (F : Multiset α) y₀ ≠ 0 := by
    rw [Multiset.toFinsupp_apply, Multiset.coe_count]
    exact ne_of_gt (List.count_pos_iff.mpr hy₀)
  exact hc (by rw [h, Finsupp.zero_apply])

/-- At inverse loop power zero with positive input the unit at the trivial monomial at the
trivial exponent, the solution value is the input at the trivial pair and zero elsewhere. -/
@[blueprint "ordinary_fourier_solution_loop_zero"]
theorem ordinaryFourierSolutionValue_loop_zero (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J]
    (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (hex00 : exponent 0 = 0)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (hchar : character 0 = 1)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hVal : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ
      (fun l m => if l = 0 ∧ m = 0 then Polynomial.C x else 0) out)
    (l : L) (m : J →₀ ℕ) :
    out l m 0 = if l = 0 ∧ m = 0 then x else 0 := by
  classical
  obtain ⟨B, cor, hIn, hall⟩ := (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree
    exponent character τ _ out).mp hVal
  obtain ⟨N, b, deg, u, hdeg, hu, hdu⟩ := exists_homogeneous_basis_with_unit Y
  rw [(hall N b deg hdeg l m 0).2]
  by_cases hrep : ∃ a, Odd (bulkDegree a) ∧ 1 < m a
  · have hm0 : m ≠ 0 := by
      rintro rfl
      obtain ⟨a, -, ha⟩ := hrep
      exact absurd ha (Nat.not_lt_zero 1)
    rw [ite_eq_right fun h => hm0 h.2]
    exact finsum_eq_zero_of_forall_eq_zero fun t => by
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr hrep))))
  · have hshape : ∀ t, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg
        B cor τ (fun l m => if l = 0 ∧ m = 0 then Polynomial.C x else 0) l m 0 t ≠ 0 →
        ∃ a' : Fin N, (0, 0, a', (0, 0), ([] : List (Fin N × (L × (J →₀ ℕ))))) = t := by
      rintro ⟨d, k, a, ⟨w, n⟩, F⟩ hs
      have hGneg : ¬ (exponent d + (((w, n) :: F.map Prod.snd).map Prod.fst).sum ≠ l ∨
          (((w, n) :: F.map Prod.snd).map Prod.snd).sum ≠ m ∨
          ((k : ℤ) < (0 : ℤ)) ∨ ¬ (F.map Prod.fst).Pairwise (· ≤ ·) ∨
          (∃ a, Odd (bulkDegree a) ∧ 1 < m a)) := by
        intro hG
        exact hs (by
          rw [ordinaryFourierSolutionRawTerm_def]
          dsimp only
          exact ite_eq_left hG)
      have hAnd := hGneg
      push Not at hAnd
      obtain ⟨hl, hm, hkz, hpw, hmr⟩ := hAnd
      have hv0 : w = 0 ∧ n = 0 := by
        by_contra h0
        apply hs
        rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only
        rw [ite_eq_right hGneg]
        rw [ite_eq_right h0, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply,
          zero_mul, mul_zero, zero_smul]
      obtain ⟨rfl, rfl⟩ := hv0
      have hk0 : k = 0 := by
        by_contra h0
        apply hs
        rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only
        rw [ite_eq_right hGneg]
        rw [ite_eq_left ⟨rfl, rfl⟩, Polynomial.coeff_C, ite_eq_right h0, map_zero,
          Finsupp.zero_apply, zero_mul, mul_zero, zero_smul]
      subst hk0
      by_cases hd0 : d = 0
      · subst hd0
        by_cases hF : F = []
        · subst hF
          have hl0 : l = 0 := by rw [← hl, hex00]; simp
          have hm0 : m = 0 := by rw [← hm]; simp
          subst hl0; subst hm0
          exact ⟨a, rfl⟩
        · exfalso
          apply hs
          rw [ordinaryFourierSolutionRawTerm_def]
          dsimp only
          rw [ite_eq_right hGneg]
          have hz : genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor
              (b a) (decide (deg a % 2 = 1)) 0
              ((F.map Prod.fst : List (Fin N)) : Multiset (Fin N)).toFinsupp
              (((0 : ℕ) : ℤ) - 0).toNat = 0 := by
            rw [show (((0 : ℕ) : ℤ) - 0).toNat = 0 from by norm_num,
              genusZeroFundamentalSolution_zero, ite_eq_right (fun h =>
                toFinsupp_ne_zero_of_ne_nil (F.map Prod.fst)
                  (fun h => hF (List.map_eq_nil_iff.mp h)) h.2)]
          rw [hz, smul_zero]
      · exfalso
        apply hs
        rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only
        rw [ite_eq_right hGneg]
        have hz : genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor
            (b a) (decide (deg a % 2 = 1)) d
            ((F.map Prod.fst : List (Fin N)) : Multiset (Fin N)).toFinsupp
            (((0 : ℕ) : ℤ) - 0).toNat = 0 := by
          rw [show (((0 : ℕ) : ℤ) - 0).toNat = 0 from by norm_num,
            genusZeroFundamentalSolution_zero, ite_eq_right (fun h => hd0 h.1)]
        rw [hz, smul_zero]
    have hsub : Function.support (ordinaryFourierSolutionRawTerm bulkDegree exponent character
        b deg B cor τ (fun l m => if l = 0 ∧ m = 0 then Polynomial.C x else 0) l m 0) ⊆
        ↑(Finset.univ.image fun a : Fin N =>
          ((0 : ↥(effectiveNumericalCurveClasses Y.structureMap)), (0 : ℕ), a,
            ((0 : L), (0 : J →₀ ℕ)), ([] : List (Fin N × (L × (J →₀ ℕ)))))) := by
      intro t ht
      rw [Finset.mem_coe, Finset.mem_image]
      obtain ⟨a', ha'⟩ := hshape t ht
      exact ⟨a', Finset.mem_univ _, ha'⟩
    rw [finsum_eq_sum_of_support_subset _ hsub,
      Finset.sum_image fun _ _ _ _ h => congrArg (fun s => s.2.2.1) h]
    by_cases hlm : l = 0 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hlm
      rw [ite_eq_left ⟨rfl, rfl⟩]
      refine (Finset.sum_congr rfl fun a _ => ?_).trans (b.sum_repr x)
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      rw [ite_eq_right (by
        rintro (h | h | h | h | h)
        · exact absurd h (by simp [hex00])
        · exact absurd h (by simp)
        · exact absurd h (by decide)
        · exact h List.Pairwise.nil
        · exact hrep h)]
      have hword : (List.flatMap (fun x => (Finsupp.toMultiset x.2).sort fun a b => a ≤ b)
            (((0 : L), (0 : J →₀ ℕ)) :: List.map Prod.snd
              ([] : List (Fin N × (L × (J →₀ ℕ)))))) = [] := by
        rw [List.map_nil, List.flatMap_singleton, Finsupp.toMultiset_zero, Multiset.sort_zero]
      rw [show (((0 : ℕ) : ℤ) - 0).toNat = 0 from by norm_num,
        genusZeroFundamentalSolution_zero, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩,
        hword, bulkKoszulSign_of_monotone _ (([] : List J).get)
          (List.pairwise_iff_get.mp
            (List.Pairwise.nil : List.Pairwise (· ≤ ·) ([] : List J))),
        Int.cast_one]
      simp [hchar]
    · rw [ite_eq_right hlm]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      refine ite_eq_left ?_
      rcases not_and_or.mp hlm with hl | hm
      · exact Or.inl fun h => hl (by rw [← h, hex00]; simp)
      · exact Or.inr (Or.inl fun h => hm (by rw [← h]; simp))

/-- At inverse loop power minus one with positive input the unit at the trivial monomial at the
trivial exponent, the solution value is the parameter. -/
@[blueprint "ordinary_fourier_solution_loop_neg_one"]
theorem ordinaryFourierSolutionValue_loop_neg_one (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J]
    (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (hex00 : exponent 0 = 0)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (hchar : character 0 = 1)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτrep : ∀ l m, (∃ a, Odd (bulkDegree a) ∧ 1 < m a) → τ l m = 0)
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hVal : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ
      (fun l m => if l = 0 ∧ m = 0 then Polynomial.C 1 else 0) out)
    (l : L) (m : J →₀ ℕ) :
    out l m (-1) = τ l m := by
  classical
  obtain ⟨B, cor, hIn, hall⟩ := (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree
    exponent character τ _ out).mp hVal
  obtain ⟨N, b, deg, u, hdeg, hu, hdu⟩ := exists_homogeneous_basis_with_unit Y
  have hr1 : b.repr 1 = Finsupp.single u 1 := by rw [← hu, b.repr_self]
  rw [(hall N b deg hdeg l m (-1)).2]
  by_cases hrep : ∃ a, Odd (bulkDegree a) ∧ 1 < m a
  · rw [hτrep l m hrep]
    exact finsum_eq_zero_of_forall_eq_zero fun t => by
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr hrep))))
  · have hshape : ∀ t, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg
        B cor τ (fun l m => if l = 0 ∧ m = 0 then Polynomial.C 1 else 0) l m (-1) t ≠ 0 →
        ∃ a' : Fin N, (0, 0, u, (0, 0), [(a', (l, m))]) = t := by
      rintro ⟨d, k, a, ⟨w, n⟩, F⟩ hs
      have hGneg : ¬ (exponent d + (((w, n) :: F.map Prod.snd).map Prod.fst).sum ≠ l ∨
          (((w, n) :: F.map Prod.snd).map Prod.snd).sum ≠ m ∨
          ((k : ℤ) < (-1 : ℤ)) ∨ ¬ (F.map Prod.fst).Pairwise (· ≤ ·) ∨
          (∃ a, Odd (bulkDegree a) ∧ 1 < m a)) := by
        intro hG
        exact hs (by
          rw [ordinaryFourierSolutionRawTerm_def]
          dsimp only
          exact ite_eq_left hG)
      have hAnd := hGneg
      push Not at hAnd
      obtain ⟨hl, hm, hkz, hpw, hmr⟩ := hAnd
      have hv0 : w = 0 ∧ n = 0 := by
        by_contra h0
        apply hs
        rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only
        rw [ite_eq_right hGneg]
        rw [ite_eq_right h0, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply,
          zero_mul, mul_zero, zero_smul]
      obtain ⟨rfl, rfl⟩ := hv0
      have hk0 : k = 0 := by
        by_contra h0
        apply hs
        rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only
        rw [ite_eq_right hGneg]
        rw [ite_eq_left ⟨rfl, rfl⟩, Polynomial.coeff_C, ite_eq_right h0, map_zero,
          Finsupp.zero_apply, zero_mul, mul_zero, zero_smul]
      subst hk0
      have ha : a = u := by
        by_contra h0
        apply hs
        rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only
        rw [ite_eq_right hGneg]
        rw [ite_eq_left ⟨rfl, rfl⟩]
        have hcoeff0 : (b.repr ((Polynomial.C 1).coeff 0)) a = 0 := by
          rw [Polynomial.coeff_C, ite_eq_left rfl, hr1, Finsupp.single_eq_of_ne h0]
        rw [hcoeff0, zero_mul, mul_zero, zero_smul]
      subst a
      have zpow : (((0 : ℕ) : ℤ) - (-1 : ℤ)).toNat = 1 := by norm_num
      by_cases hd0 : d = 0
      · rcases F with _ | ⟨y₀, _ | ⟨y₁, F'⟩⟩
        · subst hd0
          exfalso
          apply hs
          rw [ordinaryFourierSolutionRawTerm_def]
          dsimp only
          rw [ite_eq_right hGneg]
          rw [zpow, genusZeroFundamentalSolution_succ,
            ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, smul_zero]
        · obtain ⟨a', l', m'⟩ := y₀
          subst hd0
          have hl' : l' = l := by rw [← hl, hex00]; simp
          have hm' : m' = m := by rw [← hm]; simp
          obtain rfl := hl'
          obtain rfl := hm'
          exact ⟨a', rfl⟩
        · exfalso
          apply hs
          rw [ordinaryFourierSolutionRawTerm_def]
          dsimp only
          rw [ite_eq_right hGneg]
          have hzerodbc : descendantBulkCoefficient (fun j : Fin N => decide (deg j % 2 = 1))
              (((y₀ :: y₁ :: F').map Prod.fst : List (Fin N)) : Multiset (Fin N)).toFinsupp
              (fun word => cor d 0 (b u :: word.map b)) = 0 := by
            refine descendantBulkCoefficient_eq_zero_of_forall_evaluate_eq_zero _ _ _
              (fun word hw => ?_)
            have hperm : List.Perm word ((y₀ :: y₁ :: F').map Prod.fst) := by
              rw [List.mem_toFinset, List.mem_permutations] at hw
              have hcoe : List.Perm
                  ((((y₀ :: y₁ :: F').map Prod.fst : List (Fin N)) : Multiset (Fin N)).toFinsupp.toMultiset.toList)
                  ((y₀ :: y₁ :: F').map Prod.fst) := by
                apply Multiset.coe_eq_coe.mp
                rw [Multiset.coe_toList, Multiset.toFinsupp_toMultiset]
              exact hw.trans hcoe
            have hlen2 : 2 ≤ (word.map b).length := by
              rw [List.length_map, hperm.length_eq, List.length_map]
              simp only [List.length_cons]
              omega
            rw [hu]
            exact (ordinaryCor_string Y B cor hIn d 0 (word.map b)
              (Or.inr hlen2)).2
          have hz : genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor
              (b u) (decide (deg u % 2 = 1)) d
              (((y₀ :: y₁ :: F').map Prod.fst : List (Fin N)) : Multiset (Fin N)).toFinsupp
              (((0 : ℕ) : ℤ) - (-1 : ℤ)).toNat = 0 := by
            rw [zpow, genusZeroFundamentalSolution_succ,
              ite_eq_right (fun h => toFinsupp_ne_zero_of_ne_nil
                ((y₀ :: y₁ :: F').map Prod.fst) (by simp) h.2)]
            rw [hzerodbc, map_zero, smul_zero]
          rw [hz, smul_zero]
      · exfalso
        apply hs
        rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only
        rw [ite_eq_right hGneg]
        have hzerodbc : descendantBulkCoefficient (fun j : Fin N => decide (deg j % 2 = 1))
            ((F.map Prod.fst : List (Fin N)) : Multiset (Fin N)).toFinsupp
            (fun word => cor d 0 (b u :: word.map b)) = 0 := by
          refine descendantBulkCoefficient_eq_zero_of_forall_evaluate_eq_zero _ _ _
            (fun word _ => ?_)
          rw [hu]
          exact (ordinaryCor_string Y B cor hIn d 0 (word.map b) (Or.inl hd0)).2
        have hz : genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor
            (b u) (decide (deg u % 2 = 1)) d
            ((F.map Prod.fst : List (Fin N)) : Multiset (Fin N)).toFinsupp
            (((0 : ℕ) : ℤ) - (-1 : ℤ)).toNat = 0 := by
          rw [zpow, genusZeroFundamentalSolution_succ, ite_eq_right (fun h => hd0 h.1)]
          rw [hzerodbc, map_zero, smul_zero]
        rw [hz, smul_zero]
    have hsub : Function.support (ordinaryFourierSolutionRawTerm bulkDegree exponent character
        b deg B cor τ (fun l m => if l = 0 ∧ m = 0 then Polynomial.C 1 else 0) l m (-1)) ⊆
        ↑(Finset.univ.image fun a' : Fin N =>
          ((0 : ↥(effectiveNumericalCurveClasses Y.structureMap)), (0 : ℕ), u,
            ((0 : L), (0 : J →₀ ℕ)), [(a', (l, m))])) := by
      intro t ht
      rw [Finset.mem_coe, Finset.mem_image]
      obtain ⟨a', ha'⟩ := hshape t ht
      exact ⟨a', Finset.mem_univ _, ha'⟩
    rw [finsum_eq_sum_of_support_subset _ hsub,
      Finset.sum_image fun _ _ _ _ h => by
        have h' := congrArg (fun s => (s.2.2.2.2 : List (Fin N × (L × (J →₀ ℕ)))).map Prod.fst) h
        simp only [List.map_cons, List.map_nil, List.cons.injEq] at h'
        exact h'.1]
    have hval₂ : ∀ a' : Fin N,
        ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ
          (fun l m => if l = 0 ∧ m = 0 then Polynomial.C 1 else 0) l m (-1)
          (0, 0, u, (0, 0), [(a', (l, m))]) =
        b.repr (τ l m) a' • B.symm (cor 0 0 [1, b a']) := by
      intro a'
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      rw [ite_eq_right (by
        rintro (h | h | h | h | h)
        · exact absurd h (by simp [hex00])
        · exact absurd h (by simp)
        · exact absurd h (by norm_num)
        · exact h (by simp)
        · exact hrep h)]
      have hword : List.flatMap (fun x => (Finsupp.toMultiset x.2).sort fun a b => a ≤ b)
          [(0, 0), (a', l, m).2] = (Finsupp.toMultiset m).sort fun a b => a ≤ b := by
        rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        dsimp only
        rw [Finsupp.toMultiset_zero, Multiset.sort_zero, List.nil_append]
      have hsign : ((bulkKoszulSign bulkDegree
          (List.flatMap (fun x => (Finsupp.toMultiset x.2).sort fun a b => a ≤ b)
            [(0, 0), (a', l, m).2]).get : ℤ) : ℂ) = 1 := by
        rw [hword, bulkKoszulSign_of_monotone bulkDegree
          ((m.toMultiset.sort (fun a b => a ≤ b)).get)
          (List.pairwise_iff_get.mp
            (Multiset.pairwise_sort m.toMultiset (fun a b => a ≤ b))),
          Int.cast_one]
      have hr1u : (b.repr ((Polynomial.C 1).coeff 0)) u = 1 := by
        rw [Polynomial.coeff_C, ite_eq_left rfl, hr1, Finsupp.single_eq_same]
      rw [show (((0 : ℕ) : ℤ) - (-1 : ℤ)).toNat = 1 from by norm_num,
        genusZeroFundamentalSolution_succ]
      rw [ite_eq_left ⟨rfl, rfl⟩]
      have hpowne : Multiset.toFinsupp
          ((List.map Prod.fst [(a', (l, m))] : List (Fin N)) : Multiset (Fin N)) ≠ 0 :=
        toFinsupp_ne_zero_of_ne_nil _ (by simp)
      rw [ite_eq_right (fun h => hpowne h.2), hdu,
        show decide (0 % 2 = 1) = false from rfl, ite_eq_right (by simp), pow_zero, one_smul]
      rw [show List.map Prod.fst [(a', (l, m))] = [a'] from rfl,
        Multiset.coe_singleton, Multiset.toFinsupp_singleton,
        descendantBulkCoefficient_single, List.map_singleton, hu, hr1u, hsign, hchar]
      simp
    refine (Finset.sum_congr rfl fun a' _ => hval₂ a').trans ?_
    have hdual : (∑ a' : Fin N, b.repr (τ l m) a' • cor 0 0 [1, b a']) =
        cor 0 0 [1, τ l m] := by
      apply LinearMap.ext
      intro z
      rw [LinearMap.sum_apply]
      simp_rw [LinearMap.smul_apply, smul_eq_mul,
        ordinaryCor_zero_three_zero Y B cor hIn 1 _ z, one_mul]
      have hτ' : τ l m = ∑ a' : Fin N, b.repr (τ l m) a' • b a' := (b.sum_repr _).symm
      conv_rhs => rw [hτ']
      simp only [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    calc ∑ a' : Fin N, b.repr (τ l m) a' • B.symm (cor 0 0 [1, b a'])
        = B.symm (∑ a' : Fin N, b.repr (τ l m) a' • cor 0 0 [1, b a']) := by
          simp only [map_sum, map_smul]
      _ = B.symm (cor 0 0 [1, τ l m]) := by rw [hdual]
      _ = τ l m := by
          have hdualB : cor 0 0 [1, τ l m] = B (1 * τ l m) :=
            LinearMap.ext fun z => ordinaryCor_zero_three_zero Y B cor hIn 1 (τ l m) z
          rw [hdualB, one_mul, LinearEquiv.symm_apply_apply]

end HodgeAtoms
