module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_bulk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_family_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api

public section
namespace HodgeAtoms
set_option quotPrecheck false
local notation "Pos" => {a : ℕ // 0 < a}
local notation "EvenIdx[" d "]" => {a : Pos // Even (d a)}
local notation "OddIdx[" d "]" => {a : Pos // Odd (d a)}
local notation "CBulk[" d "]" => ((EvenIdx[d] →₀ ℕ) × (OddIdx[d] →₀ ℕ))

/-- Every bulk exponent is the exponent of a pair of an even and an odd part. -/
theorem exists_chartBulkToM_eq {N : ℕ} {d : Pos → ℕ} (e : Lex (Fin N × ℕ) ≃ Pos)
    (m : Lex (Fin N × ℕ) →₀ ℕ) (hm : ∀ j, Odd (d (e j)) → m j ≤ 1) :
    ∃ b : CBulk[d], (∀ a, b.2 a ≤ 1) ∧ chartBulkToM e b = m := by
  classical
  have h1 : Function.Injective fun x : EvenIdx[d] => e.symm x.1 :=
    e.symm.injective.comp Subtype.val_injective
  have h2 : Function.Injective fun x : OddIdx[d] => e.symm x.1 :=
    e.symm.injective.comp Subtype.val_injective
  refine ⟨(m.comapDomain (fun x : EvenIdx[d] => e.symm x.1) h1.injOn,
    m.comapDomain (fun x : OddIdx[d] => e.symm x.1) h2.injOn), ?_, ?_⟩
  · intro a
    rw [Finsupp.comapDomain_apply]
    exact hm _ (by rw [Equiv.apply_symm_apply]; exact a.2)
  · ext j
    rw [chartBulkToM_apply]
    by_cases h : Even (d (e j))
    · rw [chartBulkExponent_apply_of_even _ h, Finsupp.comapDomain_apply, Equiv.symm_apply_apply]
    · rw [chartBulkExponent_apply_of_not_even _ h, Finsupp.comapDomain_apply,
        Equiv.symm_apply_apply]

/-- The bidegree of an ordered bulk monomial, read from its exponent. -/
theorem monomialBidegree_chartBulkToM {N : ℕ} {d : Pos → ℕ} (e : Lex (Fin N × ℕ) ≃ Pos)
    (b : CBulk[d]) (hb : ∀ a, b.2 a ≤ 1) :
    CountableSuperPolynomialAlgebra.monomialBidegree d (b.1, b.2.support) =
      ((chartBulkToM e b).sum fun j n => (n : ℤ) * (2 - (d (e j) : ℤ)),
        ((((chartBulkToM e b).sum fun j n => n * d (e j) : ℕ)) : ZMod 2)) := by
  refine Prod.ext (chartBulkToM_monomialBidegree_fst e b hb) ?_
  have h1 : ((((chartBulkToM e b).sum fun j n => n * d (e j) : ℕ)) : ZMod 2) =
      (chartBulkToM e b).sum fun j n => (n : ZMod 2) * (d (e j) : ZMod 2) := by
    rw [Finsupp.sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => Nat.cast_mul _ _
  rw [h1, chartBulkToM_sum_zmod_two e b hb, CountableSuperPolynomialAlgebra.monomialBidegree_def]

end HodgeAtoms
