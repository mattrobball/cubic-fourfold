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

/-- A list of cone elements with zero sum consists of zeros. -/
private theorem list_eq_zero_of_sum_eq_zero {L I : Type*} [AddCommMonoid L] (C : AddSubmonoid L)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x + y = 0 → x = 0 ∧ y = 0) (f : I → L) :
    ∀ l : List I, (∀ x ∈ l, f x ∈ C) → (l.map f).sum = 0 → ∀ x ∈ l, f x = 0
  | [], _, _, x, hx => absurd hx List.not_mem_nil
  | y :: l, hl, hs, x, hx => by
    rw [List.map_cons, List.sum_cons] at hs
    have hlC : (l.map f).sum ∈ C := C.list_sum_mem fun z hz => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      exact hl w (List.mem_cons_of_mem _ hw)
    obtain ⟨h1, h2⟩ := hC _ (hl y List.mem_cons_self) _ hlC hs
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact list_eq_zero_of_sum_eq_zero C hC f l
        (fun z hz => hl z (List.mem_cons_of_mem _ hz)) h2 x hx

/-- If all exponents lie in a cone without nonzero pairs of opposite elements and the parameter
has, over the zero of the cone and without bulk variables, only positive powers of the last
variable, then at the lowest power of that variable in the input the solution value is the
coefficient of the input. -/
@[blueprint "ordinary_fourier_solution_value_lowest_exponent"]
theorem ordinaryFourierSolutionValue_lowest_exponent (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] (bulkDegree : J → ℤ) (C : AddSubmonoid L)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x + y = 0 → x = 0 ∧ y = 0)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L × ℤ)
    (hexp : ∀ d, (exponent d).1 ∈ C) (h0 : exponent 0 = 0)
    (hexp0 : ∀ d, (exponent d).1 = 0 → d = 0)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ) (hc : character 0 = 1)
    (τ : L × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ : ∀ l m, l.1 ∉ C → τ l m = 0) (hτ0 : ∀ k : ℤ, k ≤ 0 → τ (0, k) 0 = 0)
    (v : L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hv : ∀ l m, l.1 ∉ C → v l m = 0)
    (out : L × ℤ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out)
    (K : ℤ) (hvK : ∀ k < K, v (0, k) 0 = 0) (p : ℕ) :
    out (0, K) 0 (p : ℤ) = (v (0, K) 0).coeff p := by
  obtain ⟨B, cor, -, hall⟩ := (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent
    character τ v out).mp h
  obtain ⟨N, b, deg, hdeg⟩ := exists_homogeneous_basis_ordinaryCohomologyRing Y
  rw [(hall N b deg hdeg (0, K) 0 (p : ℤ)).2]
  let emb : Fin N → effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N ×
      ((L × ℤ) × (J →₀ ℕ)) × List (Fin N × ((L × ℤ) × (J →₀ ℕ))) :=
    fun a => (0, p, a, ((0, K), 0), [])
  have hinj : Function.Injective emb := fun _ _ heq => congrArg (fun t => t.2.2.1) heq
  have hlead : ∀ t, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v
      (0, K) 0 (p : ℤ) t ≠ 0 → ∃ a, emb a = t := by
    rintro ⟨d, k, a, w, factors⟩ ht
    have hguard : ¬ (exponent d + ((w :: factors.map Prod.snd).map Prod.fst).sum ≠ (0, K) ∨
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
    have hl' : exponent d + w.1 + (factors.map fun x => x.2.1).sum = (0, K) := by
      simpa only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, add_assoc]
        using hl
    have hl1 : (exponent d).1 + w.1.1 + (factors.map fun x => x.2.1.1).sum = 0 := by
      have h1 := congrArg (AddMonoidHom.fst L ℤ) hl'
      rw [map_add, map_add, map_list_sum, List.map_map] at h1
      exact h1
    have hl2 : (exponent d).2 + w.1.2 + (factors.map fun x => x.2.1.2).sum = K := by
      have h1 := congrArg (AddMonoidHom.snd L ℤ) hl'
      rw [map_add, map_add, map_list_sum, List.map_map] at h1
      exact h1
    have hm' : w.2 + (factors.map fun x => x.2.2).sum = 0 := by
      simpa only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] using hm
    have hvw : v w.1 w.2 ≠ 0 := by
      intro hw
      apply ht
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      split_ifs
      · rfl
      · simp [hw]
    have hwC : w.1.1 ∈ C := by
      by_contra hw
      exact hvw (hv _ _ hw)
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
    have hfacC : ∀ x ∈ factors, x.2.1.1 ∈ C := fun x hx => by
      by_contra hxC
      exact hfac x hx (hτ _ _ hxC)
    have hsumC : (factors.map fun x => x.2.1.1).sum ∈ C := C.list_sum_mem fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hfacC x hx
    obtain ⟨h12, h3⟩ := hC _ (C.add_mem (hexp d) hwC) _ hsumC hl1
    obtain ⟨hd, hw0⟩ := hC _ (hexp d) _ hwC h12
    have hd0 : d = 0 := hexp0 d hd
    obtain ⟨hw2, hm3⟩ : w.2 = 0 ∧ (factors.map fun x => x.2.2).sum = 0 := by
      refine ⟨Finsupp.ext fun j => ?_, Finsupp.ext fun j => ?_⟩ <;>
      · have hj := DFunLike.congr_fun hm' j
        simp only [Finsupp.add_apply, Finsupp.zero_apply] at hj ⊢
        omega
    have hx1 := list_eq_zero_of_sum_eq_zero C hC (fun x : Fin N × ((L × ℤ) × (J →₀ ℕ)) => x.2.1.1)
      factors hfacC h3
    have hx2 := list_eq_zero_of_sum_eq_zero (⊤ : AddSubmonoid (J →₀ ℕ))
      (fun x _ y _ hxy => by
        refine ⟨Finsupp.ext fun j => ?_, Finsupp.ext fun j => ?_⟩ <;>
        · have hj := DFunLike.congr_fun hxy j
          simp only [Finsupp.add_apply, Finsupp.zero_apply] at hj ⊢
          omega)
      (fun x : Fin N × ((L × ℤ) × (J →₀ ℕ)) => x.2.2) factors (fun _ _ => trivial) hm3
    have hpos : ∀ x ∈ factors, 0 < x.2.1.2 := by
      intro x hx
      by_contra hneg
      apply hfac x hx
      rw [hx2 x hx, show x.2.1 = (0, x.2.1.2) from Prod.ext (hx1 x hx) rfl]
      exact hτ0 _ (not_lt.mp hneg)
    have hwK : K ≤ w.1.2 := by
      by_contra hlt
      apply hvw
      rw [hw2, show w.1 = (0, w.1.2) from Prod.ext hw0 rfl]
      exact hvK _ (not_le.mp hlt)
    have hex2 : (exponent d).2 = 0 := by rw [hd0, h0]; rfl
    rw [hex2, zero_add] at hl2
    have hnil : factors = [] := by
      rcases factors with - | ⟨x, xs⟩
      · rfl
      exfalso
      rw [List.map_cons, List.sum_cons] at hl2
      have h1 := hpos x List.mem_cons_self
      have h2 : 0 ≤ (xs.map fun x => x.2.1.2).sum := List.sum_nonneg fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact (hpos z (List.mem_cons_of_mem _ hz)).le
      omega
    have hw3 : w.1.2 = K := by
      rw [hnil, List.map_nil, List.sum_nil, add_zero] at hl2
      exact hl2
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
    rw [hd0, hkp, hnil, show w = ((0, K), 0) from Prod.ext (Prod.ext hw0 hw3) hw2]
  have hsub : Function.support (ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg
      B cor τ v (0, K) 0 (p : ℤ)) ⊆ ((Finset.univ.image emb : Finset _) : Set _) := by
    intro t ht
    obtain ⟨a, rfl⟩ := hlead t ht
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  have hterm : ∀ a : Fin N, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg
      B cor τ v (0, K) 0 (p : ℤ) (emb a) = (b.repr ((v (0, K) 0).coeff p) a) • b a := by
    intro a
    have hguard : ¬ (exponent (0 : effectiveNumericalCurveClasses Y.structureMap) +
          (((((0, K), 0) : (L × ℤ) × (J →₀ ℕ)) :: ([] : List (Fin N × ((L × ℤ) × (J →₀ ℕ)))).map
            Prod.snd).map Prod.fst).sum ≠ (0, K) ∨
        (((((0, K), 0) : (L × ℤ) × (J →₀ ℕ)) :: ([] : List (Fin N × ((L × ℤ) × (J →₀ ℕ)))).map
            Prod.snd).map Prod.snd).sum ≠ 0 ∨
        (p : ℤ) < (p : ℤ) ∨
        ¬ (([] : List (Fin N × ((L × ℤ) × (J →₀ ℕ)))).map Prod.fst).Pairwise (· ≤ ·) ∨
        (∃ j, Odd (bulkDegree j) ∧ 1 < (0 : J →₀ ℕ) j)) := by
      simp [h0]
    dsimp only [emb]
    rw [ordinaryFourierSolutionRawTerm_def]
    dsimp only
    rw [ite_eq_right hguard]
    have hword : (((0, K), 0) :: ([] : List (Fin N × ((L × ℤ) × (J →₀ ℕ)))).map
        Prod.snd).flatMap (fun x : (L × ℤ) × (J →₀ ℕ) => x.2.toMultiset.sort (· ≤ ·)) = [] := by
      simp
    have hsign : bulkKoszulSign bulkDegree ([] : List J).get = 1 := by
      unfold bulkKoszulSign
      simp
    rw [hword, hsign]
    simp only [List.map_nil, Int.cast_one, hc, one_mul, List.prod_nil, mul_one, sub_self,
      Int.toNat_zero, Multiset.coe_nil, map_zero, genusZeroFundamentalSolution, and_self,
      ↓reduceIte]
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_image fun _ _ _ _ h => hinj h,
    Finset.sum_congr rfl fun a _ => hterm a]
  exact b.sum_repr ((v (0, K) 0).coeff p)

end HodgeAtoms
