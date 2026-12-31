module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_basis
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Multiset.Sort

public section

open AlgebraicGeometry
open scoped BigOperators Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- If all exponents lie in a cone without nonzero pairs of opposite elements and the parameter
has no constant term, the solution value at exponent zero is the constant term of the input. -/
@[blueprint "ordinary_fourier_solution_value_zero_exponent"]
theorem ordinaryFourierSolutionValue_zero_exponent (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] (bulkDegree : J → ℤ) (C : AddSubmonoid L)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x + y = 0 → x = 0 ∧ y = 0)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L) (hexp : ∀ d, exponent d ∈ C)
    (h0 : exponent 0 = 0) (hexp0 : ∀ d, exponent d = 0 → d = 0)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ) (hc : character 0 = 1)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ : ∀ l m, l ∉ C → τ l m = 0) (hτ0 : τ 0 0 = 0)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hv : ∀ l m, l ∉ C → v l m = 0)
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out) (p : ℕ) :
    out 0 0 (p : ℤ) = (v 0 0).coeff p := by
  obtain ⟨B, cor, -, hall⟩ := (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent
    character τ v out).mp h
  obtain ⟨N, b, deg, hdeg⟩ := exists_homogeneous_basis_ordinaryCohomologyRing Y
  rw [(hall N b deg hdeg 0 0 (p : ℤ)).2]
  let emb : Fin N → effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N ×
      (L × (J →₀ ℕ)) × List (Fin N × (L × (J →₀ ℕ))) :=
    fun a => (0, p, a, (0, 0), [])
  have hinj : Function.Injective emb := fun _ _ heq => congrArg (fun t => t.2.2.1) heq
  have hlead : ∀ t, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v
      0 0 (p : ℤ) t ≠ 0 → ∃ a, emb a = t := by
    rintro ⟨d, k, a, w, factors⟩ ht
    have hguard : ¬ (exponent d + ((w :: factors.map Prod.snd).map Prod.fst).sum ≠ 0 ∨
        ((w :: factors.map Prod.snd).map Prod.snd).sum ≠ 0 ∨
        (k : ℤ) < (p : ℤ) ∨ ¬ (factors.map Prod.fst).Pairwise (· ≤ ·) ∨
        (∃ j, Odd (bulkDegree j) ∧ 1 < (0 : J →₀ ℕ) j)) := by
      intro hg
      apply ht
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      exact ite_eq_left hg
    push Not at hguard
    obtain ⟨hl, hm, hkz, -, -⟩ := hguard
    have hl' : exponent d + w.1 + (factors.map fun x => x.2.1).sum = 0 := by
      simpa only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, add_assoc]
        using hl
    have hm' : w.2 + (factors.map fun x => x.2.2).sum = 0 := by
      simpa only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] using hm
    have hwC : w.1 ∈ C := by
      by_contra hw
      apply ht
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      split_ifs
      · rfl
      · simp [hv _ _ hw]
    have hfac : ∀ x ∈ factors, τ x.2.1 x.2.2 ≠ 0 := by
      intro x hx htx
      apply ht
      have hprod0 : (factors.map fun y => b.repr (τ y.2.1 y.2.2) y.1).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, by simp [htx]⟩)
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      split_ifs
      · rfl
      · simp [hprod0]
    have hfacC : ∀ x ∈ factors, x.2.1 ∈ C := fun x hx => by
      by_contra hxC
      exact hfac x hx (hτ _ _ hxC)
    have hsumC : ∀ l : List (Fin N × (L × (J →₀ ℕ))), (∀ x ∈ l, x.2.1 ∈ C) →
        (l.map fun x => x.2.1).sum ∈ C := by
      intro l hlC
      refine C.list_sum_mem fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hlC x hx
    obtain ⟨h12, h3⟩ := hC _ (C.add_mem (hexp d) hwC) _ (hsumC factors hfacC) hl'
    obtain ⟨hd, hw0⟩ := hC _ (hexp d) _ hwC h12
    obtain ⟨hw2, hm3⟩ : w.2 = 0 ∧ (factors.map fun x => x.2.2).sum = 0 := by
      refine ⟨Finsupp.ext fun j => ?_, Finsupp.ext fun j => ?_⟩ <;>
      · have hj := DFunLike.congr_fun hm' j
        simp only [Finsupp.add_apply, Finsupp.zero_apply] at hj ⊢
        omega
    have hnil : factors = [] := by
      rcases factors with - | ⟨x, xs⟩
      · rfl
      exfalso
      rw [List.map_cons, List.sum_cons] at h3 hm3
      have hx1 := (hC _ (hfacC x (List.mem_cons_self ..)) _
        (hsumC xs fun y hy => hfacC y (List.mem_cons_of_mem _ hy)) h3).1
      have hx2 : x.2.2 = 0 := by
        refine Finsupp.ext fun j => ?_
        have hj := DFunLike.congr_fun hm3 j
        simp only [Finsupp.add_apply, Finsupp.zero_apply] at hj ⊢
        omega
      exact hfac x (List.mem_cons_self ..) (by rw [hx1, hx2, hτ0])
    have hd0 : d = 0 := hexp0 d hd
    have hkp : k = p := by
      have hplek : p ≤ k := by exact_mod_cast hkz
      by_contra hkne
      obtain ⟨s, hs⟩ : ∃ s : ℕ, ((k : ℤ) - (p : ℤ)).toNat = s + 1 := ⟨k - p - 1, by omega⟩
      have hdp : d = 0 ∧ ((factors.map Prod.fst : Multiset (Fin N)).toFinsupp = 0) :=
        ⟨hd0, by simp [hnil]⟩
      apply ht
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      split_ifs
      · rfl
      · rw [hs]
        unfold genusZeroFundamentalSolution
        dsimp only
        rw [ite_eq_left hdp, smul_zero]
    refine ⟨a, ?_⟩
    rw [hd0, hkp, hnil, show w = (0, 0) from Prod.ext hw0 hw2]
  have hsub : Function.support (ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg
      B cor τ v 0 0 (p : ℤ)) ⊆ ((Finset.univ.image emb : Finset _) : Set _) := by
    intro t ht
    obtain ⟨a, rfl⟩ := hlead t ht
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  have hterm : ∀ a : Fin N, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg
      B cor τ v 0 0 (p : ℤ) (emb a) = (b.repr ((v 0 0).coeff p) a) • b a := by
    intro a
    have hguard : ¬ (exponent (0 : effectiveNumericalCurveClasses Y.structureMap) +
          ((((0, 0) : L × (J →₀ ℕ)) :: ([] : List (Fin N × (L × (J →₀ ℕ)))).map
            Prod.snd).map Prod.fst).sum ≠ 0 ∨
        ((((0, 0) : L × (J →₀ ℕ)) :: ([] : List (Fin N × (L × (J →₀ ℕ)))).map
            Prod.snd).map Prod.snd).sum ≠ 0 ∨
        (p : ℤ) < (p : ℤ) ∨
        ¬ (([] : List (Fin N × (L × (J →₀ ℕ)))).map Prod.fst).Pairwise (· ≤ ·) ∨
        (∃ j, Odd (bulkDegree j) ∧ 1 < (0 : J →₀ ℕ) j)) := by
      simp [h0]
    dsimp only [emb]
    rw [ordinaryFourierSolutionRawTerm_def]
    dsimp only
    rw [ite_eq_right hguard]
    have hword : (((0, 0) : L × (J →₀ ℕ)) :: ([] : List (Fin N × (L × (J →₀ ℕ)))).map
        Prod.snd).flatMap (fun x : L × (J →₀ ℕ) => x.2.toMultiset.sort (· ≤ ·)) = [] := by simp
    have hsign : bulkKoszulSign bulkDegree ([] : List J).get = 1 := by
      unfold bulkKoszulSign
      simp
    rw [hword, hsign]
    simp only [List.map_nil, Int.cast_one, hc, one_mul, List.prod_nil, mul_one, sub_self,
      Int.toNat_zero, Multiset.coe_nil, map_zero, genusZeroFundamentalSolution, and_self,
      ↓reduceIte]
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_image fun _ _ _ _ h => hinj h,
    Finset.sum_congr rfl fun a _ => hterm a]
  exact b.sum_repr ((v 0 0).coeff p)

end HodgeAtoms
