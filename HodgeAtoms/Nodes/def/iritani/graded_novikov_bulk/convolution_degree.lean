module

public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.convolution_equiv

public section

open scoped BigOperators

namespace HodgeAtoms

open Classical

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

/-- The first bidegree of a bulk monomial is the sum over a decomposition of the monomial. -/
theorem monomialBidegree_fst_split (d : {a : ℕ // 0 < a} → ℕ) {p : (EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)}
    {μ : BulkIndex[d]} {t : Finset OddIdx[d]} (hp : p.1 + p.2 = μ.1) (ht : t ⊆ μ.2) :
    (CountableSuperPolynomialAlgebra.monomialBidegree d (p.1, t)).1 +
      (CountableSuperPolynomialAlgebra.monomialBidegree d (p.2, μ.2 \ t)).1 =
      (CountableSuperPolynomialAlgebra.monomialBidegree d μ).1 := by
  have hbd : ∀ ν : BulkIndex[d], (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1 =
      ν.1.sum (fun a n => (n : ℤ) * (2 - (d a.1 : ℤ))) +
        ν.2.sum (fun a => 2 - (d a.1 : ℤ)) := fun ν => rfl
  have h1 : (p.1.sum fun a n => (n : ℤ) * (2 - (d a.1 : ℤ))) +
      p.2.sum (fun a n => (n : ℤ) * (2 - (d a.1 : ℤ))) =
      μ.1.sum (fun a n => (n : ℤ) * (2 - (d a.1 : ℤ))) := by
    rw [← hp]
    exact (Finsupp.sum_add_index (fun a _ => by simp)
      (fun a _ b₁ b₂ => by push_cast; ring)).symm
  have h2 := Finset.sum_sdiff (f := fun a : OddIdx[d] => 2 - (d a.1 : ℤ)) ht
  rw [hbd, hbd, hbd]
  dsimp only
  omega

variable (R : Type) [CommRing R] {H : Type} [AddCommGroup H] [Module R H]
  (GH : TauCeti.InternalGrading R H ℤ) {M : Type} [AddCommMonoid M]
  [Finset.HasAntidiagonal M]
  (degM : M →+ ℤ) (wt : M →+ ℝ)
  (d : {a : ℕ // 0 < a} → ℕ)

/-- One term of the convolution with a kernel of degree `s` has the degree of the whole. -/
theorem gradedNovikovBulkConvolution_term_mem
    (K : M → BulkIndex[d] → (H →ₗ[R] H)) (s : ℤ)
    (hK : ∀ (q : M) (μ : BulkIndex[d]) (w : ℤ) (v : H), v ∈ GH.piece w →
      K q μ v ∈ GH.piece (w + s - degM q -
        (CountableSuperPolynomialAlgebra.monomialBidegree d μ).1))
    (w : ℤ) {q : M} {μ : BulkIndex[d]} {e : M × M}
    {p : (EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)} {t : Finset OddIdx[d]}
    (he : e ∈ Finset.antidiagonal q) (hp : p ∈ Finset.antidiagonal μ.1) (ht : t ∈ μ.2.powerset)
    (v : H) (hv : v ∈ GH.piece (w - degM e.2 -
      (CountableSuperPolynomialAlgebra.monomialBidegree d (p.2, μ.2 \ t)).1)) :
    oddMonomialSign d (μ.2 \ t) t • K e.1 (p.1, t) v ∈
      GH.piece (w + s - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d μ).1) := by
  have hdeg : degM e.1 + degM e.2 = degM q := by
    rw [← map_add, Finset.mem_antidiagonal.mp he]
  have hbulk := monomialBidegree_fst_split d (Finset.mem_antidiagonal.mp hp)
    (Finset.mem_powerset.mp ht)
  have h1 := hK e.1 (p.1, t) _ v hv
  have hidx : (w - degM e.2 - (CountableSuperPolynomialAlgebra.monomialBidegree d (p.2, μ.2 \ t)).1) +
      s - degM e.1 - (CountableSuperPolynomialAlgebra.monomialBidegree d (p.1, t)).1 =
      w + s - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d μ).1 := by omega
  rw [hidx] at h1
  exact zsmul_mem h1 _

variable (K : M → BulkIndex[d] → (H →ₗ[R] H))
  (F : gradedNovikovBulkCompletion R H GH M degM wt d →ₗ[R]
    gradedNovikovBulkCompletion R H GH M degM wt d)
  (hF : ∀ (f : gradedNovikovBulkCompletion R H GH M degM wt d) (q : M) (mb : BulkIndex[d]),
    gradedNovikovBulkCoeff R H GH M degM wt d q mb (F f) =
      ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1, ∑ t ∈ mb.2.powerset,
        oddMonomialSign d (mb.2 \ t) t •
          K e.1 (p.1, t) (gradedNovikovBulkCoeff R H GH M degM wt d e.2 (p.2, mb.2 \ t) f))

include hF

/-- A convolution operator with a kernel of degree `s` takes series of degree `w` to series of
degree `w + s`. -/
theorem gradedNovikovBulkConvolution_mem_degree (s : ℤ)
    (hK : ∀ (q : M) (μ : BulkIndex[d]) (w : ℤ) (v : H), v ∈ GH.piece w →
      K q μ v ∈ GH.piece (w + s - degM q -
        (CountableSuperPolynomialAlgebra.monomialBidegree d μ).1))
    (w : ℤ) (f : gradedNovikovBulkCompletion R H GH M degM wt d)
    (hf : ∀ (q : M) (μ : BulkIndex[d]), gradedNovikovBulkCoeff R H GH M degM wt d q μ f ∈
      GH.piece (w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d μ).1))
    (q : M) (μ : BulkIndex[d]) :
    gradedNovikovBulkCoeff R H GH M degM wt d q μ (F f) ∈
      GH.piece (w + s - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d μ).1) := by
  rw [hF]
  exact Submodule.sum_mem _ fun e he => Submodule.sum_mem _ fun p hp =>
    Submodule.sum_mem _ fun t ht =>
      gradedNovikovBulkConvolution_term_mem R GH degM d K s hK w he hp ht _ (hf _ _)

/-- A convolution operator with a kernel of degree zero which is the identity at the zero index
reflects the degree: if the image of a series has degree `w`, so has the series. -/
theorem gradedNovikovBulkConvolution_mem_degree_of_mem (hwt : ∀ q, 0 ≤ wt q)
    (hK : ∀ (q : M) (μ : BulkIndex[d]) (w : ℤ) (v : H), v ∈ GH.piece w →
      K q μ v ∈ GH.piece (w - degM q -
        (CountableSuperPolynomialAlgebra.monomialBidegree d μ).1))
    (hK00 : K 0 (0, ∅) = LinearMap.id)
    (hcan : ∀ a b c : M, a + c = b + c → a = b)
    (hwtpos : ∀ q : M, q ≠ 0 → 0 < wt q)
    (w : ℤ) (f : gradedNovikovBulkCompletion R H GH M degM wt d)
    (hf : ∀ (q : M) (μ : BulkIndex[d]), gradedNovikovBulkCoeff R H GH M degM wt d q μ (F f) ∈
      GH.piece (w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d μ).1))
    (q : M) (μ : BulkIndex[d]) :
    gradedNovikovBulkCoeff R H GH M degM wt d q μ f ∈
      GH.piece (w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d μ).1) := by
  have hK' : ∀ (q : M) (μ : BulkIndex[d]) (w : ℤ) (v : H), v ∈ GH.piece w →
      K q μ v ∈ GH.piece (w + 0 - degM q -
        (CountableSuperPolynomialAlgebra.monomialBidegree d μ).1) := fun q μ w v hv => by
    rw [add_zero]
    exact hK q μ w v hv
  obtain ⟨n, hn⟩ : ∃ n, (Finset.antidiagonal q).card + gradedNovikovBulkMonomialSize d μ = n :=
    ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing q μ with
  | _ n ih =>
    let U := GH.piece (w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d μ).1)
    -- every term but the one at the zero index has the right degree
    have hterm : ∀ e ∈ Finset.antidiagonal q, ∀ p ∈ Finset.antidiagonal μ.1,
        ∀ t ∈ μ.2.powerset, (e.1 ≠ 0 ∨ p.1 ≠ 0 ∨ t ≠ ∅) →
        U.mkQ (oddMonomialSign d (μ.2 \ t) t •
          K e.1 (p.1, t) (gradedNovikovBulkCoeff R H GH M degM wt d e.2 (p.2, μ.2 \ t) f)) = 0 := by
      intro e he p hp t ht hne
      have h1 := gradedNovikovBulkConvolution_term_mem R GH degM d K 0 hK' w he hp ht _
        (ih _ (hn ▸ gradedNovikovBulkMeasure_lt wt d hwt hwtpos hcan he hp ht hne) e.2
          (p.2, μ.2 \ t) rfl)
      rw [add_zero] at h1
      exact (Submodule.Quotient.mk_eq_zero U).mpr h1
    have hsum : U.mkQ (gradedNovikovBulkCoeff R H GH M degM wt d q μ (F f)) =
        U.mkQ (oddMonomialSign d (μ.2 \ ∅) ∅ •
          K 0 (0, ∅) (gradedNovikovBulkCoeff R H GH M degM wt d q (μ.1, μ.2 \ ∅) f)) := by
      rw [hF, map_sum, Finset.sum_eq_single (0, q)]
      · rw [map_sum, Finset.sum_eq_single (0, μ.1)]
        · rw [map_sum, Finset.sum_eq_single ∅]
          · exact fun t ht hne => hterm (0, q) (Finset.mem_antidiagonal.mpr (zero_add q)) (0, μ.1)
              (Finset.mem_antidiagonal.mpr (zero_add μ.1)) t ht (Or.inr (Or.inr hne))
          · exact fun h => absurd (Finset.empty_mem_powerset _) h
        · intro p hp hne
          rw [map_sum]
          refine Finset.sum_eq_zero fun t ht => hterm (0, q)
            (Finset.mem_antidiagonal.mpr (zero_add q)) p hp t ht (Or.inr (Or.inl fun h => hne ?_))
          have h2 := Finset.mem_antidiagonal.mp hp
          rw [h, zero_add] at h2
          exact Prod.ext h h2
        · exact fun h => absurd (Finset.mem_antidiagonal.mpr (zero_add μ.1)) h
      · intro e he hne
        rw [map_sum]
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [map_sum]
        refine Finset.sum_eq_zero fun t ht => hterm e he p hp t ht (Or.inl fun h => hne ?_)
        have h2 := Finset.mem_antidiagonal.mp he
        rw [h, zero_add] at h2
        exact Prod.ext h h2
      · exact fun h => absurd (Finset.mem_antidiagonal.mpr (zero_add q)) h
    rw [Finset.sdiff_empty, oddMonomialSign_empty_right, one_zsmul, hK00,
      LinearMap.id_apply] at hsum
    exact (Submodule.Quotient.mk_eq_zero U).mp
      (hsum.symm.trans ((Submodule.Quotient.mk_eq_zero U).mpr (hf q μ)))

end HodgeAtoms
