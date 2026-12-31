module

public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.JIndex
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Fintype.Pi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api

public section

open scoped Classical

namespace HodgeAtoms

open QRR

/-- Regrouping of a sum over the index set of a J-function. If for each number `q` of insertions,
class `d` and label `i` the sum over the cotangent powers is a finite sum over the monomials of
degree `q`, then the whole sum is the sum over the pairs of a class and a monomial. -/
theorem finsum_JIndex_eq_finsum_monomials {D I E : Type} [AddCommMonoid D] [Fintype I]
    (deg : E → ℕ) (G : (Σ m : ℕ, D × (Fin m → ℕ) × I × ℕ) → ℂ) (R : D → I → E → ℂ) (k₀ : ℕ)
    (hG : {j ∈ JIndex D I | G j ≠ 0}.Finite)
    (hk : ∀ j, G j ≠ 0 → j.2.2.2.2 = k₀)
    (hR : ∀ q d, ∃ M : ℕ, (∀ k i, (∃ j, M ≤ k j) → G ⟨q, d, k, i, k₀⟩ = 0) ∧
      ∀ i, (Function.support fun e => if deg e = q then R d i e else 0).Finite ∧
        ∑ k ∈ Fintype.piFinset (fun _ : Fin q => Finset.range M), G ⟨q, d, k, i, k₀⟩ =
          ∑ᶠ e, if deg e = q then R d i e else 0)
    (hfin : (Function.support fun x : D × E =>
      if x.1 = 0 ∧ deg x.2 ≤ 1 then 0 else ∑ i, R x.1 i x.2).Finite) :
    ∑ᶠ j ∈ JIndex D I, G j =
      ∑ᶠ x : D × E, if x.1 = 0 ∧ deg x.2 ≤ 1 then 0 else ∑ i, R x.1 i x.2 := by
  have hst : ∀ (q : ℕ) (d : D) k i k', (⟨q, d, k, i, k'⟩ : Σ m : ℕ, D × (Fin m → ℕ) × I × ℕ) ∈
      JIndex D I ↔ ¬ (d = 0 ∧ q ≤ 1) := by
    intro q d k i k'
    rw [mem_JIndex_iff]
    constructor
    · rintro ⟨h0, h1⟩ ⟨hd, hq⟩
      interval_cases q
      · exact h0 ⟨rfl, hd⟩
      · exact h1 ⟨rfl, hd⟩
    · intro h
      exact ⟨fun h' => h ⟨h'.2, by omega⟩, fun h' => h ⟨h'.2, by omega⟩⟩
  let H : D × E → ℂ := fun x => if x.1 = 0 ∧ deg x.2 ≤ 1 then 0 else ∑ i, R x.1 i x.2
  let P : Finset (ℕ × D) := (hG.toFinset.image fun j => (j.1, j.2.1)) ∪
    (hfin.toFinset.image fun x => (deg x.2, x.1))
  have hL : ∑ᶠ j ∈ JIndex D I, G j =
      ∑ x ∈ P, ∑ j ∈ hG.toFinset with (j.1, j.2.1) = x, G j := by
    rw [finsum_mem_eq_sum_of_inter_support_eq (t := hG.toFinset)]
    · exact (Finset.sum_fiberwise_of_maps_to (fun j hj =>
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj)) _).symm
    · ext j
      simp only [Set.mem_inter_iff, Function.mem_support, Finset.mem_coe, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq]
      tauto
  have hRr : ∑ᶠ x : D × E, H x =
      ∑ y ∈ P, ∑ x ∈ hfin.toFinset with (deg x.2, x.1) = y, H x := by
    rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) H (by
      intro x hx
      exact Finset.mem_coe.mpr (hfin.mem_toFinset.mpr hx))]
    exact (Finset.sum_fiberwise_of_maps_to (fun j hj =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)) _).symm
  rw [hL]
  refine Eq.trans ?_ hRr.symm
  refine Finset.sum_congr rfl ?_
  rintro ⟨q, d⟩ -
  by_cases hd : d = 0 ∧ q ≤ 1
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · rintro x hx
      obtain ⟨-, hx⟩ := Finset.mem_filter.mp hx
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hx
      simp only at h1 h2
      exact ite_eq_left ⟨h2.trans hd.1, h1.le.trans hd.2⟩
    · rintro ⟨q', d', k, i, k'⟩ hj
      obtain ⟨hj, hj'⟩ := Finset.mem_filter.mp hj
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hj'
      simp only at h1 h2
      exact absurd ⟨h2.trans hd.1, h1.le.trans hd.2⟩
        ((hst q' d' k i k').mp (hG.mem_toFinset.mp hj).1)
  · obtain ⟨M, hM, hRi⟩ := hR q d
    let em : I × (Fin q → ℕ) → Σ m : ℕ, D × (Fin m → ℕ) × I × ℕ := fun x => ⟨q, d, x.2, x.1, k₀⟩
    have h1 : ∑ j ∈ hG.toFinset with (j.1, j.2.1) = (q, d), G j =
        ∑ i, ∑ k ∈ Fintype.piFinset (fun _ : Fin q => Finset.range M), G ⟨q, d, k, i, k₀⟩ := by
      rw [← Finset.sum_product' (f := fun i k => G ⟨q, d, k, i, k₀⟩),
        ← Finset.sum_filter_ne_zero (s := Finset.univ ×ˢ _)]
      symm
      refine Finset.sum_nbij em ?_ ?_ ?_ fun _ _ => rfl
      · rintro ⟨i, k⟩ hx
        obtain ⟨-, hx⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr
          ⟨hG.mem_toFinset.mpr ⟨(hst q d k i k₀).mpr hd, hx⟩, rfl⟩
      · rintro ⟨i, k⟩ - ⟨i', k'⟩ - h
        simpa [em, and_comm] using h
      · rintro ⟨q', d', k, i, k'⟩ hj₀
        obtain ⟨hj₁, hj'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj₀)
        obtain ⟨-, hj⟩ := hG.mem_toFinset.mp hj₁
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hj'
        simp only at h1 h2
        clear hj₀ hj₁ hj'
        subst h1 h2
        obtain rfl : k' = k₀ := hk _ hj
        refine ⟨(i, k), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun j => ?_⟩, hj⟩),
          rfl⟩
        by_contra h
        exact hj (hM k i ⟨j, not_lt.mp fun h' => h (Finset.mem_range.mpr h')⟩)
    have h2 : ∑ x ∈ hfin.toFinset with (deg x.2, x.1) = (q, d), H x =
        ∑ᶠ e, ∑ i, if deg e = q then R d i e else 0 := by
      let F := (hfin.toFinset.filter fun x => (deg x.2, x.1) = (q, d)).image Prod.snd
      have hF : (Function.support fun e => ∑ i, if deg e = q then R d i e else 0) ⊆ F := by
        intro e he
        have hq : deg e = q := by
          by_contra h
          exact he (Finset.sum_eq_zero fun i _ => ite_eq_right h)
        have hH : H (d, e) ≠ 0 := by
          have h' : H (d, e) = ∑ i, if deg e = q then R d i e else 0 := by
            simp only [H, hq, hd, if_false, if_true]
          rw [h']
          exact he
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(d, e), Finset.mem_filter.mpr
          ⟨hfin.mem_toFinset.mpr hH, by rw [hq]⟩, rfl⟩)
      rw [finsum_eq_sum_of_support_subset _ hF, Finset.sum_image]
      · refine Finset.sum_congr rfl ?_
        rintro ⟨d', e⟩ hx
        obtain ⟨-, hx⟩ := Finset.mem_filter.mp hx
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hx
        simp only at h1 h2
        simp only [H, h1, h2, hd, if_false, if_true]
      · rintro ⟨d₁, e₁⟩ hx ⟨d₂, e₂⟩ hy h
        obtain ⟨-, hx⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        obtain ⟨-, hy⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
        exact Prod.ext_iff.mpr ⟨(Prod.ext_iff.mp hx).2.trans (Prod.ext_iff.mp hy).2.symm, h⟩
    rw [h1, h2, finsum_sum_comm Finset.univ _ fun i _ => (hRi i).1]
    exact Finset.sum_congr rfl fun i _ => (hRi i).2

end HodgeAtoms
