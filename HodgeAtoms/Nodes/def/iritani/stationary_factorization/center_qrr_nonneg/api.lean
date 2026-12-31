module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_stage_finite
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.jStage
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
import all HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
import all HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_stage_coordinate
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_private.helpers_0
import Mathlib.Tactic

public section
open scoped Classical TensorProduct LaurentPolynomial
namespace HodgeAtoms
open QRR

variable {Γ J H : Type} [AddCommMonoid Γ] [LinearOrder J] [Ring H] [Algebra ℂ H]

namespace QRR

theorem loopCoord_jStage_of_nonneg (degΓ : Γ →+ ℤ) (ω : Γ → ℝ)
    (w : J → ℤ) (pos : J → ℕ) {I : Type} [Fintype I]
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → Polynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (dual : I → H) (M : ℕ) (c : ℕ → H)
    (n : ℕ) (t : LoopStage ω w pos H n) (k : ℕ) (i : I) :
    loopCoord ω w pos φ n k i (jStage degΓ ω w pos corr φ deg dual M c n t) =
      (if k = 1 then φ.repr 1 i • (1 : Stage ω w pos n) else 0) +
      loopCoord ω w pos φ n k i t := by
  rw [jStage_def, map_add, map_add, loopCoord_tmul, HahnSeries.coeff_single,
    Nat.cast_eq_one, smul_ite, smul_zero, finsum_mem_def]
  suffices h : ∀ (f : (Σ m : ℕ, Γ × (Fin m → ℕ) × I × ℕ) → LoopStage ω w pos H n),
      (∀ a, loopCoord ω w pos φ n k i (f a) = 0) →
      loopCoord ω w pos φ n k i (∑ᶠ a, f a) = 0 by
    rw [h _ ?_, add_zero]
    · by_cases hk : k = 1 <;> simp [hk]
    rintro ⟨m,d,v,b,l⟩
    rw [Set.indicator]
    split
    · rw [jTerm_def, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [loopCoord_tmul, HahnSeries.coeff_single, ite_eq_right (by omega), smul_zero]
    · exact map_zero _
  intro f hf
  by_cases h : (Function.support f).Finite
  · rw [finsum_eq_sum_of_support_subset f (s := h.toFinset) (by simp), map_sum]
    exact Finset.sum_eq_zero fun a _ => hf a
  · rw [finsum_of_infinite_support h, map_zero]

theorem polyBasis_repr_input (w : J → ℤ) [Fintype J]
    (d : Γ) (L : ℕ) (m : J →₀ ℕ)
    (a : {u // Even (w u)} →₀ ℕ) (s : Finset {u // Odd (w u)})
    (ha : ∀ u h, a ⟨u,h⟩ = m u)
    (hs : ∀ u h, m u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ s then 1 else 0)
    (x : ℂ) (y : J → ℂ) :
    (polyBasis Γ w).repr (x • (1 : Poly Γ w) + ∑ u, y u • polyVar Γ w u)
      ((L,d),(a,s)) =
    (if d = 0 ∧ m = 0 ∧ L = 0 then x else 0) +
    ∑ u, if d = 0 ∧ m = Finsupp.single u 1 ∧ L = 0 then y u else 0 := by
  have unique : ∀ (b : {u // Even (w u)} →₀ ℕ) (t : Finset {u // Odd (w u)})
      (v : J →₀ ℕ), (∀ u h, b ⟨u,h⟩ = v u) →
      (∀ u h, v u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ t then 1 else 0) →
      (a = b ∧ s = t ↔ m = v) := by
    intro b t v hb ht
    constructor
    · rintro ⟨rfl,rfl⟩
      ext u
      by_cases h : Even (w u)
      · exact (ha u h).symm.trans (hb u h)
      · exact (hs u (Int.not_even_iff_odd.mp h)).trans (ht u (Int.not_even_iff_odd.mp h)).symm
    · rintro rfl
      constructor
      · ext ⟨u,h⟩; exact (ha u h).trans (hb u h).symm
      · ext ⟨u,h⟩
        have he := (hs u h).symm.trans (ht u h)
        split_ifs at he <;> simp_all only [iff_self]
  have h1 : AddMonoidAlgebra.basis (ℕ × Γ) ℂ (0, 0) = 1 := by simp; rfl
  have coord : ∀ (b : {u // Even (w u)} →₀ ℕ) (t : Finset {u // Odd (w u)})
      (v : J →₀ ℕ), (∀ u h, b ⟨u,h⟩ = v u) →
      (∀ u h, v u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ t then 1 else 0) →
      ∀ z : ℂ, (polyBasis Γ w).repr (z • polyBasis Γ w ((0,0),(b,t))) ((L,d),(a,s)) =
        if d = 0 ∧ m = v ∧ L = 0 then z else 0 := by
    intro b t v hb ht z
    have h := unique b t v hb ht
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      Prod.mk.injEq, smul_eq_mul, mul_ite, mul_one, mul_zero]
    congr 1
    apply propext
    grind
  rw [map_add, Finsupp.add_apply, map_sum, Finsupp.finsetSum_apply]
  congr 1
  · have e : (1 : Poly Γ w) = polyBasis Γ w ((0,0),(0,∅)) := by
      exact (polyBasis_zero w).symm
    rw [e]
    exact coord _ _ _ (by simp) (by simp) _
  · refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : Even (w u)
    · have e : polyVar Γ w u = polyBasis Γ w ((0,0),(Finsupp.single ⟨u,hu⟩ 1,∅)) := by
        rw [polyBasis_apply, extBasis_empty, h1, polyVar_even_tmul w u hu]
        simp [MvPolynomial.X]; rfl
      rw [e]
      apply coord
      · intro j hj; simp [Finsupp.single_apply, Subtype.ext_iff]
      · intro j hj
        have hne : u ≠ j := fun h => (Int.not_even_iff_odd.mpr hj) (h ▸ hu)
        simp [hne]
    · have ho := Int.not_even_iff_odd.mp hu
      have e : polyVar Γ w u = polyBasis Γ w ((0,0),(0,{⟨u,ho⟩})) := by
        rw [polyBasis_apply, extBasis_singleton, h1, polyVar_odd_tmul w u ho]
        simp; rfl
      rw [e]
      apply coord
      · intro j hj
        have hne : u ≠ j := fun h => hu (h.symm ▸ hj)
        simp [hne]
      · intro j hj; simp [Finsupp.single_apply, Subtype.ext_iff, eq_comm]

end QRR

variable [Fintype J] (φ : Module.Basis J ℂ H) (deg : J → ℕ)
  (dual : J → H) (e : H[T;T⁻¹])
  (cor : ∀ n : ℕ, Γ → (Fin n → H) → (Fin n → ℕ) → ℂ[T;T⁻¹])
  (U : Finset (J ×ₗ (ℕ ×ₗ ℤ))) (ρ : Γ → ℤ) (hρ : ρ 0 = 0)
  (d : Γ) (L : ℕ) (m : ↥U →₀ ℕ) (k : ℕ) (i : J)

include hρ in
theorem centerTwistedBigJ_nonneg :
    (-1 : ℂ) ^ ρ d * φ.repr ((twistedBigJCoefficient φ deg dual e cor d
      (m.embDomain (Function.Embedding.subtype _)) k).coeff
        (m.sum (fun u c => (c : ℤ) * bulkLam u.1) - L - ρ d)) i =
    (if d = 0 ∧ m = 0 ∧ L = 0 then (if k = 1 then φ.repr 1 i else 0) else 0) +
    ∑ u : ↥U, if d = 0 ∧ m = Finsupp.single u 1 ∧ L = 0 then
      (if k = bulkPow u.1 then φ.repr (φ (bulkCls u.1)) i else 0) else 0 := by
  let ι : ↥U ↪ J ×ₗ (ℕ ×ₗ ℤ) := Function.Embedding.subtype _
  have h0 : m.embDomain ι = 0 ↔ m = 0 := by
    simp
  have h1 : ∀ u, m.embDomain ι = Finsupp.single (ι u) 1 ↔ m = Finsupp.single u 1 := by
    intro u
    rw [← Finsupp.embDomain_single, (Finsupp.embDomain_injective ι).eq_iff]
  have expand : twistedBigJCoefficient φ deg dual e cor d (m.embDomain ι) k =
      (if d = 0 ∧ m = 0 ∧ k = 1 then 1 else 0) +
      ∑ u ∈ m.support, if d = 0 ∧ m = Finsupp.single u 1 ∧ k = bulkPow u.1 then
        LaurentPolynomial.C (φ (bulkCls u.1)) * LaurentPolynomial.T (bulkLam u.1) else 0 := by
    simp only [twistedBigJCoefficient, Nat.cast_nonneg, or_true, ite_true, add_zero,
      Finsupp.support_embDomain, Finset.sum_map, h0, h1, Nat.cast_eq_one, Nat.cast_inj]
    rfl
  rw [expand, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, Finsupp.add_apply,
    mul_add, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, map_sum,
    Finsupp.finsetSum_apply, Finset.mul_sum]
  congr 1
  · by_cases hd : d = 0
    · subst d
      by_cases hm : m = 0
      · subst m
        by_cases hk : k = 1 <;> by_cases hL : L = 0 <;> simp [hk, hρ, hL, LaurentPolynomial.coeff_one]
      · simp [hm]
    · simp [hd]
  · symm
    rw [← Finset.sum_subset (Finset.subset_univ m.support) (by
      intro u _ hu
      apply ite_eq_right
      rintro ⟨_,rfl,_⟩
      simp at hu)]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hd : d = 0
    · subst d
      by_cases hm : m = Finsupp.single u 1
      · subst m
        have hl : bulkLam u.1 = bulkLam u.1 - (L : ℤ) ↔ L = 0 := by omega
        by_cases hk : k = bulkPow u.1 <;> by_cases hL : L = 0 <;>
          simp [hk, hρ, Finsupp.sum_single_index, hl, hL]
      · simp [hm]
    · simp [hd]

include hρ in
theorem centerQrrBigJ_nonneg (degΓ : Γ →+ ℤ) (ω : Γ → ℝ)
    (hω : ∀ d e, ω (d + e) = ω d + ω e) (hω0 : ∀ d, 0 ≤ ω d)
    (w : ↥U → ℤ) (pos : ↥U → ℕ)
    (corr : ∀ n : ℕ, Γ → (Fin n → H) → (Fin n → ℕ) → Polynomial ℂ)
    (φd : J → H) (M : ℕ) (c : ℕ → H)
    (a : {u // Even (w u)} →₀ ℕ) (s : Finset {u // Odd (w u)})
    (ha : ∀ u h, a ⟨u,h⟩ = m u)
    (hs : ∀ u h, m u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ s then 1 else 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ f : Poly Γ w,
      Ideal.Quotient.mk (filtration ω w pos n) f =
        loopCoord ω w pos φ n k i (jStage degΓ ω w pos corr φ deg φd M c n
          (∑ u : ↥U, (HahnSeries.single (bulkPow u.1 : ℤ)
            (Ideal.Quotient.mk (filtration ω w pos n) (polyVar Γ w u))) ⊗ₜ[ℂ]
              φ (bulkCls u.1))) →
      (polyBasis Γ w).repr f ((L,d),(a,s)) =
        (-1 : ℂ) ^ ρ d * φ.repr ((twistedBigJCoefficient φ deg dual e cor d
          (m.embDomain (Function.Embedding.subtype _)) k).coeff
            (m.sum (fun u c => (c : ℤ) * bulkLam u.1) - L - ρ d)) i := by
  obtain ⟨N,hN⟩ := polyBasis_repr_eq_of_eventually_mk_eq ω w pos hω hω0 ((L,d),(a,s))
  refine ⟨N, fun n hn f hf => ?_⟩
  rw [centerTwistedBigJ_nonneg φ deg dual e cor U ρ hρ d L m k i]
  have hp := polyBasis_repr_input w d L m a s ha (fun u h => by
        by_cases hmem : (⟨u,h⟩ : {x // Odd (w x)}) ∈ s <;> simp [hs u h, hmem]) (if k = 1 then φ.repr 1 i else 0)
      (fun u => if k = bulkPow u.1 then φ.repr (φ (bulkCls u.1)) i else 0)
  refine Eq.trans ?_ (hp.trans ?_)
  swap
  · congr 1
    · split_ifs <;> rfl
    · refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> rfl
  apply hN n hn
  rw [hf, loopCoord_jStage_of_nonneg, map_sum]
  let π := Ideal.Quotient.mkₐ ℂ (filtration ω w pos n)
  change _ = π _
  rw [map_add π, map_smul π, map_one π, map_sum π]
  congr 1
  · by_cases hk : k = 1 <;> simp [hk]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [loopCoord_tmul, HahnSeries.coeff_single, Nat.cast_inj, map_smul π]
    by_cases hk : k = bulkPow u.1 <;> simp [π, hk]

end HodgeAtoms
