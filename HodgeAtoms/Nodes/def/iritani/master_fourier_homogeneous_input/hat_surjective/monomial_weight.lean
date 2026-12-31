module

public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.monomial
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.recognition

public section

namespace HodgeAtoms

/-- The epsilon sign squares to one. -/
theorem monomialEpsilonSign_mul_self {J I : Type*} [LinearOrder J] [LinearOrder I] (e : J ≃ I)
    (oddI : I → Bool) (m : J →₀ ℕ) : monomialEpsilonSign e oddI m * monomialEpsilonSign e oddI m = 1 := by
  rw [monomialEpsilonSign_eq, ← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩

/-- The bulk weight of a monomial is the first degree of its bulk index. -/
theorem monomialEquiv_symm_weight {J : Type*} [DecidableEq J] (e : J ≃ {a : ℕ // 0 < a})
    (degI : {a : ℕ // 0 < a} → ℕ) (θ : J → ℤ) (hθ : ∀ a, θ (e.symm a) = 2 - (degI a : ℤ))
    (mb : BulkMonomialIndex degI) :
    (((monomialEquiv e degI).symm mb).val).sum (fun j n => (n : ℤ) * θ j) =
      (CountableSuperPolynomialAlgebra.monomialBidegree degI mb).1 := by
  classical
  rw [monomialEquiv_symm_val, Finsupp.sum_equivMapDomain, monomialIndexExponent_eq]
  simp only [hθ]
  show (mb.1.mapDomain Subtype.val + ∑ a ∈ mb.2, Finsupp.single a.val 1).sum
      (fun a n => (n : ℤ) * (2 - (degI a : ℤ))) =
    mb.1.sum (fun a n => (n : ℤ) * (2 - (degI a.1 : ℤ))) + mb.2.sum (fun a => 2 - (degI a.1 : ℤ))
  rw [Finsupp.sum_add_index (fun a _ => by simp) (fun a _ b₁ b₂ => by push_cast; ring),
    Finsupp.sum_mapDomain_index (fun a => by simp) (fun a b₁ b₂ => by push_cast; ring),
    Finsupp.sum_finsetSum _ _ _ (fun a => by simp) (fun a b₁ b₂ => by push_cast; ring)]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.sum_single_index (by simp)]
  simp

end HodgeAtoms
