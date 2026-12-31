module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.matrix
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Finsupp.SMulWithZero
public import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

public section
namespace HodgeAtoms

/-- Multiplication by a matrix of series independent of z acts on the finite
coefficient vectors by the signed convolution in the other two indices. -/
theorem novikovMatrix_convolution
    {D M I J A R : Type*} [Add D] [Finset.HasAntidiagonal D] [Add M]
    [Finset.HasAntidiagonal M] [Fintype I] [Ring A] [Ring R]
    (sign : M → M → ℤ) (read : ℕ → D → M → R →+ A)
    (f : I → R) (K : I → J → R)
    (p : D → M → (I × ℕ →₀ A)) (S : I → D → M → (J →₀ A))
    (q : J × ℕ →₀ A) (d : D) (m : M)
    (hq : ∀ j k, q (j, k) = read k d m (∑ i, f i * K i j))
    (hmul : ∀ i j k, read k d m (f i * K i j) =
      ∑ a ∈ Finset.antidiagonal k, ∑ u ∈ Finset.antidiagonal d,
        ∑ v ∈ Finset.antidiagonal m, (sign v.1 v.2 : A) *
          read a.1 u.1 v.1 (f i) * read a.2 u.2 v.2 (K i j))
    (hp : ∀ v ∈ Finset.antidiagonal m, ∀ i k e, read k e v.1 (f i) = p e v.1 (i, k))
    (hs : ∀ v ∈ Finset.antidiagonal m, ∀ i j k e,
      read k e v.2 (K i j) = if k = 0 then S i e v.2 j else 0) :
    q = ∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m,
      sign v.1 v.2 • (p u.1 v.1).sum (fun t c =>
        (S t.1 u.2 v.2).sum fun j a => Finsupp.single (j, t.2) (c * a)) := by
  classical
  ext ⟨j, k⟩
  rw [hq, map_sum]
  have hentry (u : D × D) (v : M × M) :
      ((p u.1 v.1).sum (fun t c =>
        (S t.1 u.2 v.2).sum fun l a => Finsupp.single (l, t.2) (c * a))) (j, k) =
        ∑ i, p u.1 v.1 (i, k) * S i u.2 v.2 j :=
    novikovMatrix_apply (p u.1 v.1) (fun i => S i u.2 v.2) j k
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, hentry,
    zsmul_eq_mul, Finset.mul_sum]
  conv_rhs =>
    enter [2, u]
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hmul, Finset.sum_eq_single_of_mem (k, 0)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero k))]
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv => ?_
    rw [hp v hv, hs v hv, ite_eq_left rfl, mul_assoc]
  · intro a ha hne
    have hn : a.2 ≠ 0 := by
      intro h
      have he := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
      rw [h, Nat.add_zero] at he
      exact hne (Prod.ext he h)
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v hv => ?_
    rw [hs v hv, ite_eq_right hn, mul_zero]

end HodgeAtoms
