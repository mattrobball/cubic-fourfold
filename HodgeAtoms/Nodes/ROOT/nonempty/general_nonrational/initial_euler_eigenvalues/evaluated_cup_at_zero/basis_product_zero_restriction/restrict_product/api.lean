module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
public import Mathlib.RingTheory.TensorProduct.Free
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1

public section

open scoped TensorProduct
open LinearMap (BilinForm)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

namespace HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution

/-- Let `ρ` be an algebra map that kills `F 0` and every curve coefficient other than the one at
`1`. If the curve coefficient at `1` is `1`, the divisor pairing vanishes there and the reduced
coefficients at `1` vanish off the zero profile, then `ρ` of `x` times a coordinate of the
evaluated product of two basis vectors is `ρ x` times the constant structure coefficient. -/
theorem restrict_mul_basis_product {A V L M_Y S : Type*}
    [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype L] [LinearOrder L] [DecidableEq L]
    [CommMonoid M_Y] [CommRing S] [Algebra ℂ S]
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
    (ρ : A →ₐ[ℂ] S)
    (hρF : ∀ x ∈ F 0, ρ x = 0)
    (hc_one : c_Y 1 = 1)
    (hpair : ∀ l, pair l 1 = 0)
    (hρc : ∀ d, d ≠ 1 → ρ (c_Y d) = 0)
    (ha : ∀ (i j k : L) (I : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ), I ≠ 0 → a i j k 1 I = 0)
    (σ : A → S) (hσ : ∀ y, σ y = ρ y) (t : L → L → L → ℂ)
    (ht : ∀ i j m, a i j m 1 0 = t i j m)
    (x : A) (i j k : L) :
    σ (x * (Algebra.TensorProduct.basis A φ).repr (star (1 ⊗ₜ[ℂ] φ i) (1 ⊗ₜ[ℂ] φ j)) k) =
      σ x * algebraMap ℂ S (∑ m : L, t i j m * φ.repr (d_dual m) k) := by
  classical
  simp only [hσ, ← ht]
  unfold filteredActualQuantumCoefficientSubstitution at hfil
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hexp, _, hfin, hsum, _, _, hstar, _⟩ :=
    hfil
  have hexp_one : ρ (exp_v 1) = 1 := by
    obtain ⟨N, hN⟩ := hexp 1 0
    have h1 := hN (N + 1) (by omega)
    have h0 : (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, (pair l 1) • v l) = 0 :=
      Finset.sum_eq_zero fun l _ => by rw [hpair l, zero_smul]
    have h2 : (∑ r ∈ Finset.range (N + 1),
        (((Nat.factorial r : ℂ)⁻¹) •
          (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, (pair l 1) • v l) ^ r)) = 1 := by
      rw [h0, Finset.sum_range_succ']
      simp
    rw [h2] at h1
    have h3 := hρF _ h1
    rwa [map_sub, map_one, sub_eq_zero] at h3
  have hmono : ∀ l : List {l : L // l ≠ l₀ ∧ deg l ≠ 2},
      (l.map (fun x => (u' x) ^ ((0 : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) x))).prod = 1 := by
    intro l
    induction l with
    | nil => rfl
    | cons b t ih => rw [List.map_cons, List.prod_cons, ih, Pi.zero_apply, pow_zero, one_mul]
  have hceval : ∀ m : L, ρ (c_eval i j m) = algebraMap ℂ S (a i j m 1 0) := by
    intro m
    let p₀ : M_Y × ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) := (1, 0)
    have hmem := hsum i j m 0 (insert p₀ (hfin i j m 0).toFinset) (fun p hp =>
      Finset.mem_insert_of_mem ((hfin i j m 0).mem_toFinset.mpr hp))
    have h1 := hρF _ hmem
    rw [map_sub, sub_eq_zero, map_sum] at h1
    rw [h1, Finset.sum_eq_single_of_mem p₀ (Finset.mem_insert_self _ _)]
    · have he : (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, pair l 1 * h l) = 0 :=
        Finset.sum_eq_zero fun l _ => by rw [hpair l, zero_mul]
      simp only [p₀]
      rw [he, Complex.exp_zero, mul_one, map_smul, map_mul, map_mul, hc_one, map_one,
        hexp_one, one_mul, one_mul, hmono, map_one, Algebra.algebraMap_eq_smul_one]
    · intro p _ hp
      by_cases hd : p.1 = 1
      · have hI : p.2 ≠ 0 := fun hI => hp (Prod.ext hd hI)
        rw [hd, ha i j m p.2 hI, zero_mul, zero_smul, map_zero]
      · rw [map_smul, map_mul, map_mul, hρc _ hd, zero_mul, zero_mul, smul_zero]
  have hrepr : (Algebra.TensorProduct.basis A φ).repr
        (star (1 ⊗ₜ[ℂ] φ i) (1 ⊗ₜ[ℂ] φ j)) k =
      ∑ m : L, c_eval i j m * algebraMap ℂ A (φ.repr (d_dual m) k) := by
    rw [hstar i j, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, Finsupp.smul_apply, Algebra.TensorProduct.basis_repr_tmul, one_smul,
      Finsupp.mapRange_apply, smul_eq_mul]
  rw [hrepr, map_mul, map_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, hceval m, AlgHom.commutes, map_mul]

end HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution
