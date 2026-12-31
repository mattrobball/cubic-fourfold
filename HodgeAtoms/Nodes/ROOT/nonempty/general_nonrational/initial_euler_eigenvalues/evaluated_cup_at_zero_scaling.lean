module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1.api
public import Mathlib.RingTheory.TensorProduct.Free

public section

open scoped TensorProduct
open LinearMap (BilinForm)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

namespace HodgeAtoms

open HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution

/-- Left scaling for the evaluated product of a filtered admissible substitution,
against a second factor `1 ⊗ φ l`: the coefficient `a` pulls out as a scalar
multiplication on the tensor product. -/
theorem evaluatedCupAtZero_star_left_scaling {A V L M_Y : Type*}
    [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype L] [LinearOrder L] [DecidableEq L]
    [CommMonoid M_Y]
    {grading : ℤ × ZMod 2 → Submodule ℂ A}
    [GradedRing grading]
    [SupercommutativeAlgebra A grading]
    {𝒜 : ZMod 2 → Submodule ℂ A}
    [GradedAlgebra 𝒜]
    {𝒱 : ZMod 2 → Submodule ℂ V}
    [DirectSum.Decomposition 𝒱]
    {F : ℕ → Ideal A}
    {φ : Module.Basis L ℂ V}
    {l₀ : L}
    {deg : L → ℤ}
    {B : BilinForm ℂ V}
    {d_dual : L → V}
    {BA : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ A}
    {pair : {l : L // l ≠ l₀ ∧ deg l = 2} → M_Y → ℂ}
    {c_Y : M_Y → A}
    {a : L → L → L → M_Y → ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) → ℂ}
    {u : L → A}
    {h : {l : L // l ≠ l₀ ∧ deg l = 2} → ℂ}
    {v : {l : L // l ≠ l₀ ∧ deg l = 2} → A}
    {u' : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → A}
    {exp_v : M_Y → A}
    {c_eval : L → L → L → A}
    {star : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V)}
    (hfil : filteredActualQuantumCoefficientSubstitution
      grading 𝒜 𝒱 F φ l₀ deg B d_dual BA pair c_Y a u h v u' exp_v c_eval star)
    (a : A) (i l : L) :
    star (a ⊗ₜ[ℂ] φ i) ((1 : A) ⊗ₜ[ℂ] φ l) =
      a • star ((1 : A) ⊗ₜ[ℂ] φ i) ((1 : A) ⊗ₜ[ℂ] φ l) := by
  induction a using DirectSum.Decomposition.inductionOn (ℳ := 𝒜) with
  | zero =>
    simp only [TensorProduct.zero_tmul, map_zero, AddMonoidHom.zero_apply, zero_smul]
  | homogeneous m =>
    have h1 : (1 : A) ∈ 𝒜 0 := SetLike.GradedOne.one_mem
    have h := star_tmul hfil
      _ 0 ((deg i : ℤ) : ZMod 2) ((deg l : ℤ) : ZMod 2) (m : A) 1
      (φ i) (φ l)
      m.2 h1
      (basis_mem hfil i)
      (basis_mem hfil l)
    simpa using h
  | add x y hx hy =>
    simp only [TensorProduct.add_tmul, map_add, AddMonoidHom.add_apply, add_smul, hx, hy]

/-- Coordinate sum for the evaluated product of a filtered admissible substitution:
the `k`-th coordinate of `star v (1 ⊗ φ l)` in the tensor-product basis is the sum
over `i` of the `i`-th coordinate of `v` times the `k`-th coordinate of
`star (1 ⊗ φ i) (1 ⊗ φ l)`. -/
theorem evaluatedCupAtZero_star_coord_sum {A V L M_Y : Type*}
    [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype L] [LinearOrder L] [DecidableEq L]
    [CommMonoid M_Y]
    {grading : ℤ × ZMod 2 → Submodule ℂ A}
    [GradedRing grading]
    [SupercommutativeAlgebra A grading]
    {𝒜 : ZMod 2 → Submodule ℂ A}
    [GradedAlgebra 𝒜]
    {𝒱 : ZMod 2 → Submodule ℂ V}
    [DirectSum.Decomposition 𝒱]
    {F : ℕ → Ideal A}
    {φ : Module.Basis L ℂ V}
    {l₀ : L}
    {deg : L → ℤ}
    {B : BilinForm ℂ V}
    {d_dual : L → V}
    {BA : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ A}
    {pair : {l : L // l ≠ l₀ ∧ deg l = 2} → M_Y → ℂ}
    {c_Y : M_Y → A}
    {a : L → L → L → M_Y → ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) → ℂ}
    {u : L → A}
    {h : {l : L // l ≠ l₀ ∧ deg l = 2} → ℂ}
    {v : {l : L // l ≠ l₀ ∧ deg l = 2} → A}
    {u' : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → A}
    {exp_v : M_Y → A}
    {c_eval : L → L → L → A}
    {star : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V)}
    (hfil : filteredActualQuantumCoefficientSubstitution
      grading 𝒜 𝒱 F φ l₀ deg B d_dual BA pair c_Y a u h v u' exp_v c_eval star)
    (v : A ⊗[ℂ] V) (l k : L) :
    (Algebra.TensorProduct.basis A φ).repr (star v ((1 : A) ⊗ₜ[ℂ] φ l)) k =
      ∑ i, (Algebra.TensorProduct.basis A φ).repr v i *
        (Algebra.TensorProduct.basis A φ).repr
          (star ((1 : A) ⊗ₜ[ℂ] φ i) ((1 : A) ⊗ₜ[ℂ] φ l)) k := by
  have hterm : ∀ i : L,
      (Algebra.TensorProduct.basis A φ).repr
          (star ((Algebra.TensorProduct.basis A φ).repr v i •
              (Algebra.TensorProduct.basis A φ) i)
            ((1 : A) ⊗ₜ[ℂ] φ l)) k =
        (Algebra.TensorProduct.basis A φ).repr v i *
          (Algebra.TensorProduct.basis A φ).repr
            (star ((1 : A) ⊗ₜ[ℂ] φ i)
              ((1 : A) ⊗ₜ[ℂ] φ l)) k := by
    intro i
    have h1 : (Algebra.TensorProduct.basis A φ).repr v i •
          (Algebra.TensorProduct.basis A φ) i =
        (Algebra.TensorProduct.basis A φ).repr v i ⊗ₜ[ℂ] φ i := by
      rw [Algebra.TensorProduct.basis_apply]
      exact (TensorProduct.tmul_eq_smul_one_tmul _ _).symm
    have h2 : star ((Algebra.TensorProduct.basis A φ).repr v i •
            (Algebra.TensorProduct.basis A φ) i)
          ((1 : A) ⊗ₜ[ℂ] φ l) =
        (Algebra.TensorProduct.basis A φ).repr v i •
          star ((1 : A) ⊗ₜ[ℂ] φ i)
            ((1 : A) ⊗ₜ[ℂ] φ l) := by
      rw [h1]
      exact evaluatedCupAtZero_star_left_scaling hfil
        ((Algebra.TensorProduct.basis A φ).repr v i) i l
    rw [h2, map_smul]
    simp only [Finsupp.smul_apply, smul_eq_mul]
  calc (Algebra.TensorProduct.basis A φ).repr
          (star v ((1 : A) ⊗ₜ[ℂ] φ l)) k
      = (Algebra.TensorProduct.basis A φ).repr
          (star (∑ i, (Algebra.TensorProduct.basis A φ).repr v i •
              (Algebra.TensorProduct.basis A φ) i)
            ((1 : A) ⊗ₜ[ℂ] φ l)) k :=
        congrArg (fun w : A ⊗[ℂ] V =>
          (Algebra.TensorProduct.basis A φ).repr
            (star w ((1 : A) ⊗ₜ[ℂ] φ l)) k)
          ((Algebra.TensorProduct.basis A φ).sum_repr v).symm
    _ = ∑ i, (Algebra.TensorProduct.basis A φ).repr
            (star ((Algebra.TensorProduct.basis A φ).repr v i •
                (Algebra.TensorProduct.basis A φ) i)
              ((1 : A) ⊗ₜ[ℂ] φ l)) k := by
        simp only [map_sum, AddMonoidHom.finsetSum_apply, Finsupp.finsetSum_apply]
    _ = ∑ i, (Algebra.TensorProduct.basis A φ).repr v i *
          (Algebra.TensorProduct.basis A φ).repr
            (star ((1 : A) ⊗ₜ[ℂ] φ i)
              ((1 : A) ⊗ₜ[ℂ] φ l)) k :=
        Finset.sum_congr rfl fun i _ => hterm i

end HodgeAtoms
