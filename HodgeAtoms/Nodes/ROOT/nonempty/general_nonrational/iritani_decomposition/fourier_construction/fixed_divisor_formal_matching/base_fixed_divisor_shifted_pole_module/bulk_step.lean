module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.tangent_mem
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import TauCeti.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.Polynomial.AlgebraMap

public noncomputable section

namespace HodgeAtoms

universe u

/-- The bulk recursion propagates a subgroup condition from the primary
columns with empty bulk monomial to arbitrary dressed positive loops. -/
theorem fundamentalSolutionTangentCoefficient_mem_of_bulk_bridge
    {A H : Type*} {D J I : Type u}
    [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [AddMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (odd : J → Bool)
    (cor : D → ℕ → List H → Module.Dual A H) (b : I → H) (bo : I → Bool)
    (S : AddSubgroup (ℤ → H))
    (hs : ∀ (a : ℤ → H) (c : A) (n : ℕ), a ∈ S → (fun i => c • a (i - n)) ∈ S)
    (hi : ∀ a ∈ S, (fun i => a (i + 1)) ∈ S)
    (hzero : ∀ d t, (fun i : ℤ => if i ≤ 0 then
      genusZeroFundamentalSolution pairing bulk odd cor (b t) (bo t) d 0 (-i).toNat
      else 0) ∈ S)
    (hbridge : ∀ (t : I) (s : J) (d : D) (m : J →₀ ℕ),
      ∃ q : D → (J →₀ ℕ) → (I →₀ A), ∀ r : ℕ,
        ((fourierLeftBulkCoefficient (fun j => if odd j then 1 else 0) s m : ℤ) : A) •
          genusZeroFundamentalSolution pairing bulk odd cor (b t) (bo t) d
            (m + Finsupp.single s 1) (r + 1) =
          fundamentalSolutionTangentCoefficient pairing bulk odd cor b bo
            (fun e w => (q e w).mapDomain (fun j => (j, 0))) d m (-(r : ℤ)))
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ A)) (d : D) (m : J →₀ ℕ) :
    fundamentalSolutionTangentCoefficient pairing bulk odd cor b bo p d m ∈ S := by
  classical
  let V (e : D) (w : J →₀ ℕ) (t : I) (i : ℤ) := if i ≤ 0 then
    genusZeroFundamentalSolution pairing bulk odd cor (b t) (bo t) e w (-i).toNat else 0
  let sq (w : J →₀ ℕ) := ∀ j, odd j = true → w j ≤ 1
  have down {v w : J →₀ ℕ} (hw : sq w) (h : v ≤ w) : sq v :=
    fun j hj => (h j).trans (hw j hj)
  have splitM (w : J →₀ ℕ) : w = 0 ∨ ∃ v s, w = v + Finsupp.single s 1 := by
    induction w using Finsupp.induction_add_single_one with
    | zero => exact Or.inl rfl
    | add_single_one s v _ => exact Or.inr ⟨v, s, rfl⟩
  have columns (w : J →₀ ℕ) (hw : sq w) : ∀ e t, V e w t ∈ S := by
    induction w using WellFounded.induction (measure (fun v : J →₀ ℕ => v.degree)).wf with
    | h w ih =>
      intro e t
      rcases splitM w with rfl | ⟨v, s, rfl⟩
      · exact hzero e t
      have hv : sq v := down hw le_self_add
      obtain ⟨q, hq⟩ := hbridge t s e v
      let u := fun x y => (q x y).mapDomain (fun j => (j, (0 : ℕ)))
      let T := fundamentalSolutionTangentCoefficient pairing bulk odd cor b bo u e v
      have ht : T ∈ S := by
        apply fundamentalSolutionTangentCoefficient_mem_of_shift pairing bulk odd cor b bo
          u e v S hs
        intro x y j hy
        have hlt : y.degree < (v + Finsupp.single s 1).degree := by
          rw [map_add, Finsupp.degree_single]
          exact Nat.lt_succ_of_le (Finsupp.degree_mono hy)
        exact ih y hlt (down hv hy) x j
      have htpos (i : ℤ) (h : 0 < i) : T i = 0 := by
        unfold T
        rw [fundamentalSolutionTangentCoefficient_eq_sum pairing bulk odd cor b bo u e v i hv]
        apply Finset.sum_eq_zero
        intro x _
        apply Finset.sum_eq_zero
        intro y _
        have hb : ∀ a ∈ (u x.1 y.1).support, (a.2 : ℤ) < i := by
          intro a ha
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
          simpa using h
        simp only [fundamentalSolutionPolynomialCoefficient_above pairing bulk odd cor b bo
          (u x.1 y.1) x.2 y.2 i hb, smul_zero]
      let c := fourierLeftBulkCoefficient (fun j => if odd j then 1 else 0) s v
      have hc : c ≠ 0 := by
        have hn : ¬ ∃ j, Odd (if odd j then (1 : ℤ) else 0) ∧
            1 < v j + Finsupp.single s 1 j := by
          rintro ⟨j, hj, h⟩
          have ho : odd j = true := by
            by_contra hh
            simp [hh] at hj
          exact (not_lt_of_ge (hw j ho)) (by rwa [Finsupp.add_apply])
        unfold c
        rw [fourierLeftBulkCoefficient_of_not_repeated _ s v hn]
        exact mul_ne_zero (pow_ne_zero _ (by decide)) (by omega)
      have hinv : algebraMap ℚ A ((c : ℚ)⁻¹) * (c : A) = 1 := by
        have hne : (c : ℚ) ≠ 0 := by exact_mod_cast hc
        simpa using congrArg (algebraMap ℚ A) (inv_mul_cancel₀ hne)
      have he : V e (v + Finsupp.single s 1) t =
          fun i => algebraMap ℚ A ((c : ℚ)⁻¹) • T (i - 0 + 1) := by
        funext i
        rw [sub_zero]
        by_cases h : i < 0
        · let r := (-(i + 1)).toNat
          have hr : -(r : ℤ) = i + 1 := by unfold r; omega
          have hr' : (-i).toNat = r + 1 := by unfold r; omega
          have hq' : (c : A) • genusZeroFundamentalSolution pairing bulk odd cor
              (b t) (bo t) e (v + Finsupp.single s 1) (r + 1) = T (i + 1) := by
            rw [← hr]
            exact hq r
          unfold V
          rw [ite_eq_left (by omega), hr', ← hq', ← mul_smul, hinv, one_smul]
        · rw [htpos _ (by omega), smul_zero]
          unfold V
          split
          · have hn : v + Finsupp.single s 1 ≠ 0 := by
              intro h0
              have := DFunLike.congr_fun h0 s
              simp at this
            rw [show (-i).toNat = 0 by omega, genusZeroFundamentalSolution_zero]
            simp [hn]
          · rfl
      rw [he]
      simpa only [Nat.cast_zero] using hs _ (algebraMap ℚ A ((c : ℚ)⁻¹)) 0 (hi T ht)
  by_cases hm : sq m
  · exact fundamentalSolutionTangentCoefficient_mem_of_shift pairing bulk odd cor b bo p d m
      S hs (fun e v t h => columns v (down hm h) e t)
  · have he : fundamentalSolutionTangentCoefficient pairing bulk odd cor b bo p d m = 0 :=
      funext fun i => fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree
        pairing bulk odd cor b bo p d m i hm
    rw [he]
    exact S.zero_mem

end HodgeAtoms
