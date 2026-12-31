module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.loop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.matrix
public import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Data.Finsupp.SMulWithZero

public section
namespace HodgeAtoms

/-- A scalar loop shift plus a signed convolution of coefficientwise linear maps
in basis and loop coordinates. -/
theorem novikovLoopAction {A H I D M : Type*} [CommRing A] [Ring H] [Module A H]
    [Fintype I] [Add D] [Add M] [Finset.HasAntidiagonal D] [Finset.HasAntidiagonal M]
    (φ : Module.Basis I A H) (f : D → M → Polynomial H)
    (sign : M → M → ℤ) (T : D → M → H →ₗ[A] H)
    (d : D) (m : M) (c : A) :
    let read (g : Polynomial H) := g.support.sum fun n =>
      ∑ i, Finsupp.single (i, n) (φ.repr (g.coeff n) i)
    read (Polynomial.X * (c • f d m) +
      ∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m,
        sign v.1 v.2 • (f u.1 v.1).sum fun n a => Polynomial.monomial n (T u.2 v.2 a)) =
    (read (f d m)).sum (fun t a => Finsupp.single (t.1, t.2 + 1) (c * a)) +
      ∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m,
        sign v.1 v.2 • (read (f u.1 v.1)).sum fun t a =>
          (φ.repr (T u.2 v.2 (φ t.1))).sum fun j b => Finsupp.single (j, t.2) (a * b) := by
  classical
  intro read
  have ev (g : Polynomial H) (j : I) (k : ℕ) : read g (j, k) = φ.repr (g.coeff k) j :=
    novikovLoopCoordinate φ g j k
  ext ⟨j,k⟩
  rw [ev, Polynomial.coeff_add, map_add, Finsupp.add_apply, Finsupp.add_apply]
  congr 1
  · rw [Finsupp.sum_apply, Finsupp.sum]
    cases k with
    | zero => simp [Finsupp.single_apply]
    | succ n =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_smul, map_smul, Finsupp.smul_apply,
        smul_eq_mul, Finset.sum_eq_single (j,n)]
      · rw [ev, Finsupp.single_eq_same]
      · rintro ⟨i,l⟩ _ h
        simp only [Finsupp.single_apply, Prod.mk.injEq, Nat.succ.injEq]
        exact if_neg (fun e => h (Prod.ext e.1 e.2))
      · intro h
        simp [Finsupp.notMem_support_iff.mp h]
  · simp only [Polynomial.finsetSum_coeff, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    let g := f u.1 v.1
    let L := T u.2 v.2
    have h : (g.sum fun n a => Polynomial.monomial n (L a)).coeff k = L (g.coeff k) := by
      rw [Polynomial.coeff_sum, Polynomial.sum_def, Finset.sum_eq_single k]
      · simp
      · intro n _ hn
        simp [Finsupp.single_apply, hn]
      · intro hn
        simp [Polynomial.notMem_support_iff.mp hn]
    rw [Polynomial.coeff_smul, h, map_zsmul, Finsupp.smul_apply, Finsupp.smul_apply,
      novikovMatrix_apply (read g) (fun i => φ.repr (L (φ i))) j k]
    congr 1
    have hh := congrArg (fun x => φ.repr (L x) j) (φ.sum_repr (g.coeff k))
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hh
    simp only [ev]
    exact hh.symm

end HodgeAtoms
