module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyBasis
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.polyVar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_stage_finite
import Mathlib.Tactic

public section
open scoped TensorProduct Classical
namespace HodgeAtoms.QRR

/-- Sorting by all labels gives the same basis element as placing the commuting
variables first and sorting just the exterior generators. -/
theorem polyBasis_eq_sorted_prod {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
    (w : J → ℤ) (m : J →₀ ℕ)
    (a : {u // Even (w u)} →₀ ℕ) (s : Finset {u // Odd (w u)})
    (ha : ∀ u h, a ⟨u,h⟩ = m u)
    (hs : ∀ u h, m u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ s then 1 else 0) :
    polyBasis Γ w ((0,0),(a,s)) =
      ((m.support.sort (· ≤ ·)).map fun j => polyVar Γ w j ^ m j).prod := by
  have evenMul (j : evenVar w) (k : ℕ) (b : evenVar w →₀ ℕ)
      (x : ExteriorAlgebra ℂ (oddVar w →₀ ℂ)) :
      ((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ]
        ((MvPolynomial.X j : MvPolynomial (evenVar w) ℂ) ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (oddVar w →₀ ℂ)))) ^ k *
        ((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ] (MvPolynomial.monomial b (1 : ℂ) ⊗ₜ[ℂ] x)) =
        (1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ]
          (MvPolynomial.monomial (Finsupp.single j k + b) (1 : ℂ) ⊗ₜ[ℂ] x) := by
    simp only [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
  have oddMul (b : evenVar w →₀ ℕ) (x y : ExteriorAlgebra ℂ (oddVar w →₀ ℂ)) :
      ((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ] ((1 : MvPolynomial (evenVar w) ℂ) ⊗ₜ[ℂ] x)) *
        ((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ] (MvPolynomial.monomial b (1 : ℂ) ⊗ₜ[ℂ] y)) =
      (1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ] (MvPolynomial.monomial b (1 : ℂ) ⊗ₜ[ℂ] (x*y)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have aux : ∀ t : Finset J, t ⊆ m.support →
      ∃ (b : evenVar w →₀ ℕ) (r : Finset (oddVar w)),
        (∀ j : evenVar w, b j = if j.val ∈ t then m j.val else 0) ∧
        (∀ j : oddVar w, j ∈ r ↔ j.val ∈ t) ∧
        ((t.sort (· ≤ ·)).map fun j => polyVar Γ w j ^ m j).prod =
          ((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ]
           (MvPolynomial.monomial b (1 : ℂ) ⊗ₜ[ℂ]
            (Finsupp.basisSingleOne (R := ℂ) (ι := oddVar w)).ExteriorAlgebra r) : Poly Γ w) := by
    intro t
    induction t using Finset.induction_on_min with
    | empty =>
      intro _
      refine ⟨0, ∅, by simp, by simp, ?_⟩
      rw [exteriorAlgebra_basisSingleOne_eq]
      simp; rfl
    | insert u t hlt ih =>
      intro ht
      obtain ⟨b,r,hb,hr,he⟩ := ih (fun j hj => ht (Finset.mem_insert_of_mem hj))
      have hu : u ∉ t := fun h => (hlt u h).false
      have hsort := Finset.sort_insert (· ≤ ·) (fun j hj => (hlt j hj).le) hu
      by_cases h : Even (w u)
      · refine ⟨Finsupp.single ⟨u,h⟩ (m u) + b, r, ?_, ?_, ?_⟩
        · rintro ⟨j,hj⟩
          by_cases hju : j = u
          · subst j; simp [hb, hu]
          · simp [hb, hju, Subtype.ext_iff]
        · rintro ⟨j,hj⟩
          have hne : j ≠ u := fun e => Int.not_even_iff_odd.mpr hj (e.symm ▸ h)
          simp [hr, hne]
        · rw [hsort, List.map_cons, List.prod_cons, he, polyVar_even_tmul w u h]
          exact evenMul ⟨u,h⟩ (m u) b _
      · have ho := Int.not_even_iff_odd.mp h
        have hm : m u = 1 := by
          have hn := Finsupp.mem_support_iff.mp (ht (Finset.mem_insert_self u t))
          rw [hs u ho] at hn ⊢
          split_ifs at hn ⊢ <;> first | rfl | contradiction
        let v : oddVar w := ⟨u,ho⟩
        refine ⟨b, insert v r, ?_, ?_, ?_⟩
        · rintro ⟨j,hj⟩
          have hne : j ≠ u := fun e => h (e ▸ hj)
          simp [hb, hne]
        · intro j; simp [hr, v, Subtype.ext_iff]
        · have hv : v ∉ r := fun e => hu ((hr v).mp e)
          have hvle : ∀ j ∈ r, v ≤ j := fun j hj => (hlt j.val ((hr j).mp hj)).le
          rw [hsort, List.map_cons, List.prod_cons, he, hm, pow_one, polyVar_odd_tmul w u ho,
            exteriorAlgebra_basisSingleOne_eq, exteriorAlgebra_basisSingleOne_eq,
            Finset.sort_insert (· ≤ ·) hvle hv, List.map_cons, List.prod_cons]
          exact oddMul b _ _
  obtain ⟨b,r,hb,hr,he⟩ := aux m.support (Finset.Subset.refl _)
  have hba : b = a := by
    ext ⟨u,h⟩
    rw [hb, ha]
    by_cases h0 : m u = 0 <;> simp [Finsupp.mem_support_iff, h0]
  have hrs : r = s := by
    ext ⟨u,h⟩
    rw [hr, Finsupp.mem_support_iff]
    change m u ≠ 0 ↔ _
    rw [hs u h]
    by_cases he : (⟨u,h⟩ : oddVar w) ∈ s <;> simp [he]
  subst b r
  rw [he, polyBasis_apply]
  have h1 : AddMonoidAlgebra.basis (ℕ × Γ) ℂ (0, 0) = 1 := by simp; rfl
  rw [h1, MvPolynomial.coe_basisMonomials]

end HodgeAtoms.QRR
