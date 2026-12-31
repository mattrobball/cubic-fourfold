module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.taylor_data.api
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.loop_pair
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Tactic
public noncomputable section
open scoped Classical
open Polynomial
namespace HodgeAtoms
variable {G : Type*} [AddCancelCommMonoid G] {T : TwistData G}
    {D I H : Type*} [LinearOrder I] [Ring H] [Algebra ℂ H]
    [AddCommMonoid D] [Fintype I] {Hc : ℤ → Submodule ℂ H} {wt rk : G →+ ℤ}
    {E : D → TwistSeries T} {S : I → D × (I →₀ ℕ) → ℕ → H} {b : Module.Basis I ℂ H}
    {deg : I → ℤ} {wD : D → ℤ}
/-- The zero-root scalar correction convolves a family along each inverse-degree ray. -/
theorem exists_factorPair_scalarDel (h : SolutionData T Hc wt rk E S b deg wD)
    {τ : G → H} {v : G → Polynomial H} (hp : FactorPair T Hc wt 1 τ v)
    (u : ℕ → G) (hu0 : u 0 = 0) (hu : ∀ j, u j ∈ T.K ∧ T.good (u j))
    (hl : ∀ j g, T.sgn (u j) g = 1) (hr : ∀ j g, T.sgn g (u j) = 1)
    (hwt : ∀ j, wt (u j) = -2 * j) (x : G →+ ℤ)
    (hx : ∀ g ∈ T.K, 0 ≤ x g) (hxu : ∀ j, x (u j) = j)
    (σ : G →+ ℕ) (hσ : ∀ j, σ (u j) = 0)
    (hF : ∀ g, σ g ≠ 0 → ∀ p, familyValue T E S b τ v g p = 0)
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (ι : LaurentPolynomial R →+* LaurentPolynomial H)
    (hC : ∀ a : ℚ, ι (algebraMap ℚ (LaurentPolynomial R) a) =
      LaurentPolynomial.C (algebraMap ℂ H (a : ℂ)))
    (ht : ∀ j : ℕ, ι (LaurentPolynomial.T j) = LaurentPolynomial.T j) :
    ∃ v', FactorPair T Hc wt 1 τ v' ∧
    (∀ g, σ g ≠ 0 → ∀ p, familyValue T E S b τ v' g p = 0) ∧
    ∀ g, g ∈ T.K ∧ T.good g → ∀ (lo : ℤ) (V : ℤ → LaurentPolynomial H),
    (∀ (j : ℕ), (j : ℤ) ≤ x g → ∀ q, q + u j = g → ∀ z,
      familyValue T E S b τ v q z = (V (x g + lo - j)).coeff z) →
    (∀ (j : ℕ), (j : ℤ) ≤ x g → ∃ q : G, q + u j = g) →
    ∀ p, familyValue T E S b τ v' g p =
      (∑ k ∈ Finset.Icc lo (x g + lo),
        ι ((scalarDelSeries 0).coeff (x g + lo - k)) * V k).coeff p := by
  obtain ⟨c,hc0,hc⟩ := scalarDelSeries_zero_monomial (H := R)
  let f (j : ℕ) := TwistSeries.ofFun T fun g => if g = u j then (c j : ℂ) else 0
  have hf (j : ℕ) (g : G) : (f j).coeff g = if g = u j then (c j : ℂ) else 0 := by
    unfold f
    rw [TwistSeries.ofFun_coeff]
    split
    · rfl
    · rename_i hn
      exact (ite_eq_right (fun he : g = u j => hn (he.symm ▸ hu j))).symm
  have he (j : ℕ) (g : G) (hg : (f j).coeff g ≠ 0) : g = u j := by
    by_contra hne
    exact hg (by rw [hf,ite_eq_right hne])
  have hcomm (j : ℕ) (t : TwistSeries T) : t * f j = f j * t := by
    rw [← one_smul ℂ (f j * t)]
    apply TwistSeries.mul_eq_smul_mul
    intro p q _ hq _
    rw [he j q hq,hl,hr,one_mul]
  have h0 : f 0 = 1 := by
    apply TwistSeries.ext_of_mem
    intro g _ _
    rw [hf,hu0,hc0,Rat.cast_one,TwistSeries.coeff_one]
  obtain ⟨v',hp',hv⟩ := exists_factorPair_loop_mul h hp f hcomm h0
    (fun j g hg => by rw [he j g hg,hwt])
  have hB (g : G) (p : G × G) (hp : p ∈ T.anti g) (j : ℕ) (hj : (x g).toNat < j) :
      (f j).coeff p.2 = 0 := by
    by_contra hn
    obtain ⟨hp1,_,heq⟩ := (T.mem_anti _ _).mp hp
    rw [he j _ hn] at heq
    have := hx _ hp1
    rw [← heq,map_add,hxu] at hj
    omega
  refine ⟨v',hp',?_,?_⟩
  · intro g hn z
    by_cases hg : g ∈ T.K ∧ T.good g
    · rw [hv g hg _ (hB g)]
      apply Finset.sum_eq_zero
      intro j _
      apply Finset.sum_eq_zero
      intro p hp
      by_cases hz : (f j).coeff p.2 = 0
      · rw [hz,mul_zero,zero_smul]
      rw [← ((T.mem_anti _ _).mp hp).2.2,map_add,he j _ hz,hσ,add_zero] at hn
      rw [hF _ hn,smul_zero]
    exact familyValue_eq_zero E S b τ v' g hg _
  intro g hg lo V hV hy z
  rw [hv g hg _ (hB g),AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  have hxg := hx _ hg.1
  apply Finset.sum_bij (fun (j : ℕ) _ => x g + lo - j)
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro i _ j _ heq
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact ⟨(x g + lo - k).toNat,Finset.mem_range.mpr (by omega),by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    have hj' : (j : ℤ) ≤ x g := by omega
    obtain ⟨q,hq⟩ := hy j hj'
    rw [sub_sub_cancel,hc,map_mul,hC,ht,mul_assoc,
      (LaurentPolynomial.commute_T _ (V _)).eq,LaurentPolynomial.coeff_C_mul,
      LaurentPolynomial.coeff_mul_T,← Algebra.smul_def,← hV j hj' q hq,
      Finset.sum_eq_single (q,u j)]
    · simp only [hr,hf,if_true,one_mul]
    · intro p hp hn
      have hne : p.2 ≠ u j := by
        intro heq
        have hh := ((T.mem_anti _ _).mp hp).2.2
        rw [heq] at hh
        exact hn (Prod.ext (add_right_cancel (hh.trans hq.symm)) heq)
      rw [hf,ite_eq_right hne,mul_zero,zero_smul]
    · intro hn
      have hnq : ¬(q ∈ T.K ∧ T.good q) :=
        fun hh => hn ((T.mem_anti _ _).mpr ⟨hh.1,(hu j).1,hq⟩)
      rw [familyValue_eq_zero E S b τ v q hnq,smul_zero]
end HodgeAtoms
