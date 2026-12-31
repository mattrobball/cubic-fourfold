module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.output_flow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_nonneg.negative.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.laurent
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.contraction
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Tactic

public section
open scoped Classical LaurentPolynomial
namespace HodgeAtoms
open QRR

/-- The stable negative-mode formula with the Euler and Novikov
normalizations removed, expressed in terms of the output correlator. -/
theorem centerTwistedBigJ_neg_normalized {Γ J H : Type} [Zero Γ] [LinearOrder J]
    [Fintype J] [Ring H] [Algebra ℂ H] [Module ℚ H]
    (φ : Module.Basis J ℂ H) (deg : J → ℕ) (dual : J → H) (e : H[T;T⁻¹])
    (cor : ∀ n : ℕ, Γ → (Fin n → H) → (Fin n → ℕ) → ℂ[T;T⁻¹])
    (corr : ∀ n : ℕ, Γ → (Fin n → H) → (Fin n → ℕ) → Polynomial ℂ)
    (hcp : ∀ n d (v : Fin n → J) k, Odd (∑ i, deg (v i)) → corr n d (fun i => φ (v i)) k = 0)
    (hc2 : ∀ n a k, n ≤ 2 → corr n 0 a k = 0)
    (γ : J → J → Polynomial ℂ) (R : ℂ[T;T⁻¹]) (ρ : ℤ) (d : Γ)
    (hcor : ∀ n a k, cor n d a k = R *
      (LaurentPolynomial.C ((-1 : ℂ) ^ (-ρ)) * LaurentPolynomial.T (-ρ)) *
        polyInvLambdaToLaurent (corr n d a k))
    (q : ℕ) (b : J)
    (hY : ∀ i, AddMonoidAlgebra.map (φ.coord b).toAddMonoidHom
      (LaurentPolynomial.C (dual i) * e) * R = polyInvLambdaToLaurent (γ b i))
    (U : Finset (J ×ₗ (ℕ ×ₗ ℤ))) (m : ↥U →₀ ℕ) (L : ℕ) :
    let cls := fun u : ↥U => bulkCls u.1
    let pow := fun u : ↥U => bulkPow u.1
    let C := fun r e (v : Fin r → J) k => corr r e (fun i => φ (v i)) k
    (-1 : ℂ) ^ ρ * φ.repr ((twistedBigJCoefficient φ deg dual e cor d
      (m.embDomain (Function.Embedding.subtype _)) (-(q : ℤ)-1)).coeff
        (m.sum (fun u n => (n : ℤ) * bulkLam u.1) - L - ρ)) b =
    descendantBulkCoefficient (fun j => decide (Odd (deg (cls j)))) m fun l =>
      ((∏ i, (-1 : ℤ) ^ pow (l.get i)) •
        outputCorrelator deg γ C l.length d (cls ∘ l.get) (pow ∘ l.get) (q,b)).coeff L := by
  intro cls pow C
  let odd := fun j => decide (Odd (deg (cls j)))
  let A : H →+ ℂ :=
    { toFun := fun y => (-1 : ℂ) ^ ρ * φ.repr y b
      map_zero' := by simp
      map_add' := by intro x y; rw [map_add, Finsupp.add_apply, mul_add] }
  rw [show m.sum (fun u n => (n : ℤ) * bulkLam u.1) - L - ρ =
      m.sum (fun u n => (n : ℤ) * bulkLam u.1) + (-(L : ℤ) - ρ) by omega,
    centerTwistedBigJ_neg]
  dsimp only
  split
  · rename_i h
    obtain ⟨rfl, hm⟩ := h
    rw [map_zero, Finsupp.zero_apply, mul_zero]
    symm
    refine descendantBulkCoefficient_eq_zero_of_forall_evaluate_eq_zero _ _ _ fun l hl => ?_
    have hlen : l.length = m.degree := by
      simp only [List.mem_toFinset, List.mem_permutations] at hl
      rw [hl.length_eq,
        Multiset.length_toList, Finsupp.card_toMultiset]
      rfl
    rw [outputCorrelator_def]
    simp only [C, hc2 (l.length+1) _ _ (by omega), mul_zero, Finset.sum_const_zero,
      smul_zero, Polynomial.coeff_zero]
  · symm
    refine descendantBulkCoefficient_contraction odd m A.toRatLinearMap _ _ ?_
    intro l hl
    rw [outputCorrelator_def, Finset.smul_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    let v := (Fin.snoc (α := fun _ => J) (cls ∘ l.get) i : Fin (l.length+1) → J)
    let k := (Fin.snoc (α := fun _ => ℕ) (pow ∘ l.get) q : Fin (l.length+1) → ℕ)
    let p := corr (l.length+1) d (fun j => φ (v j)) k
    let N := m.toMultiset.countP (fun j => odd j = true)
    let s := ∏ j, (-1 : ℤ) ^ pow (l.get j)
    have ha : Fin.snoc (α := fun _ => H) (fun j => φ (cls (l.get j))) (φ i) =
        fun j => φ (v j) := by
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [v]
    have hs : (-1 : ℂ) ^ (l.map pow).sum = (s : ℂ) := by
      have he : (l.map pow).sum = ∑ j, pow (l.get j) := by
        refine Eq.trans ?_ (List.sum_ofFn (f := pow ∘ l.get))
        rw [← List.map_ofFn, List.ofFn_get]
      dsimp only [s]
      rw [he, Finset.prod_pow_eq_pow_sum, Int.cast_pow, Int.cast_neg, Int.cast_one]
    change (s • ((-1 : Polynomial ℂ) ^ deg i * (γ b i * p))).coeff L =
      (-1 : ℂ) ^ ρ * φ.coord b ((((-1 : H[T;T⁻¹]) ^ (N * deg i) *
        (LaurentPolynomial.C (dual i) * e)) *
        AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom
          (LaurentPolynomial.C ((-1 : ℂ) ^ (l.map pow).sum) *
            cor (l.length+1) d (Fin.snoc (fun j => φ (cls (l.get j))) (φ i)) k)).coeff
              (-(L : ℤ) - ρ))
    rw [ha, hcor, hs]
    by_cases h : Odd (∑ j, deg (v j))
    · have hz : p = 0 := hcp _ d v k h
      dsimp only [p] at hz ⊢
      simp [hz]
    · rw [Fin.sum_univ_castSucc] at h
      simp only [v, Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply] at h
      have hsign : (-1 : H[T;T⁻¹]) ^ (N * deg i) = (-1 : H[T;T⁻¹]) ^ deg i :=
        terminal_odd_sign (deg ∘ cls) m l hl (deg i) h
      rw [hsign]
      exact (normalized_output_coeff (φ.coord b) _ R _ p (hY i) ρ s (deg i) L).symm

end HodgeAtoms
