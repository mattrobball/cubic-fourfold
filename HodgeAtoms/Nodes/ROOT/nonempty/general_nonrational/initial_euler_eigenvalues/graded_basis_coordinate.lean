module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module

public section

open scoped DirectSum

namespace HodgeAtoms

/-- In a basis `φ` of a direct sum `⨁ n, A n` whose members are homogeneous (`φ j` lies in the
summand of degree `deg j`), the coordinate of a homogeneous element of degree `m` along a member of
another degree is zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.graded_basis_coordinate"]
theorem gradedBasis_repr_of_ne {R : Type*} [CommRing R] {A : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] {J : Type*} [Fintype J] [DecidableEq J]
    (φ : Module.Basis J R (⨁ n, A n)) (deg : J → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a) (m : ℕ) (x : A m) (i : J)
    (hi : deg i ≠ m) : φ.repr (DirectSum.of _ m x) i = 0 := by
  classical
  set c := φ.repr (DirectSum.of _ m x)
  let π : (⨁ n, A n) →ₗ[R] (⨁ n, A n) :=
    DirectSum.lof R ℕ A (deg i) ∘ₗ DirectSum.component R ℕ A (deg i)
  have hπof : ∀ (n : ℕ) (a : A n),
      π (DirectSum.of _ n a) = if n = deg i then DirectSum.of _ n a else 0 := by
    intro n a
    by_cases h : n = deg i
    · subst h
      simp only [π, LinearMap.comp_apply, if_true, ← DirectSum.lof_eq_of R,
        DirectSum.component.lof_self]
    · simp [π, h, ← DirectSum.lof_eq_of R, DirectSum.component.of]
  have hπφ : ∀ j, π (φ j) = if deg j = deg i then φ j else 0 := by
    intro j
    obtain ⟨a, ha⟩ := hφ j
    rw [ha, hπof]
  have hπx : π (DirectSum.of _ m x) = 0 := by
    rw [hπof, if_neg (Ne.symm hi)]
  have hsum : π (DirectSum.of _ m x) = ∑ j, c j • (if deg j = deg i then φ j else 0) := by
    conv_lhs => rw [← φ.sum_repr (DirectSum.of _ m x)]
    simp only [map_sum, map_smul, hπφ, c]
  have h0 := congrArg (fun y => φ.repr y i) (hsum.symm.trans hπx)
  simp only [map_sum, map_smul, map_zero, apply_ite, Module.Basis.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one] at h0
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i (fun j _ hj => by
    split_ifs <;> simp [Finsupp.single_apply, hj]) (by simp)] at h0
  simpa using h0

end HodgeAtoms
