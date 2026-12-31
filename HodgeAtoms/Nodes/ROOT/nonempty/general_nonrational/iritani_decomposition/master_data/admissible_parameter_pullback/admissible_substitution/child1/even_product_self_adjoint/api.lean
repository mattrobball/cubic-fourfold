module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1

public section

open scoped TensorProduct
open LinearMap (BilinForm)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

namespace HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution

/-- Two additive functions on `A ⊗ V` agree if they agree on the tensors `x ⊗ φ j` with `x`
homogeneous for the parity. -/
theorem addMonoidHom_ext_homogeneous_tmul {A V L N : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup V]
    [Module ℂ V] [Fintype L] [AddCommMonoid N] (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜]
    (φ : Module.Basis L ℂ V) (f g : (A ⊗[ℂ] V) →+ N)
    (h : ∀ (p : ZMod 2) (x : A) (j : L), x ∈ 𝒜 p → f (x ⊗ₜ[ℂ] φ j) = g (x ⊗ₜ[ℂ] φ j)) :
    f = g := by
  have h1 : ∀ (x : A) (j : L), f (x ⊗ₜ[ℂ] φ j) = g (x ⊗ₜ[ℂ] φ j) := fun x j => by
    refine DirectSum.Decomposition.inductionOn 𝒜
      (motive := fun x => f (x ⊗ₜ[ℂ] φ j) = g (x ⊗ₜ[ℂ] φ j)) ?_ (fun {p} m => h p m j m.2)
      (fun x y hx hy => ?_) x
    · rw [TensorProduct.zero_tmul, map_zero, map_zero]
    · rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
  refine AddMonoidHom.ext fun t => ?_
  refine TensorProduct.inductionOn t (fun x v => ?_) fun x y hx hy => by
    rw [map_add, map_add, hx, hy]
  rw [← φ.sum_repr v, TensorProduct.tmul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← TensorProduct.smul_tmul]
  exact h1 _ j

/-- Each vector of the dual basis of a filtered admissible substitution has the parity of the basis
vector it is dual to. -/
theorem dual_mem_parity {A V L M_Y : Type*}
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
    (l : L) : d_dual l ∈ 𝒱 (deg l : ZMod 2) := by
  classical
  rw [filteredActualQuantumCoefficientSubstitution.eq_def] at hfil
  obtain ⟨_, _, _, _, _, _, _, hφ, hnd, horth, hdual, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hfil
  have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  have hzero : ∀ q ≠ (deg l : ZMod 2), (DirectSum.decompose 𝒱 (d_dual l) q : V) = 0 := by
    intro q hq
    refine hnd.1 _ fun y => ?_
    refine DFunLike.congr_fun (f := B (DirectSum.decompose 𝒱 (d_dual l) q : V)) (g := 0)
      (φ.ext fun j => ?_) y
    rw [LinearMap.zero_apply]
    by_cases hj : (deg j : ZMod 2) = q
    · have h := hdual l j
      rw [ite_eq_right fun h => hq (hj.symm.trans (congrArg (fun t => (deg t : ZMod 2)) h)),
        ← DirectSum.sum_support_decompose 𝒱 (d_dual l), map_sum, LinearMap.sum_apply] at h
      by_cases hs : q ∈ (DirectSum.decompose 𝒱 (d_dual l)).support
      · rwa [Finset.sum_eq_single_of_mem q hs fun q' _ hq' => horth q' _ _ _ (SetLike.coe_mem _)
          (hφ j) fun h => hq' ((h2 _ _ h).trans hj)] at h
      · rw [DFinsupp.notMem_support_iff.mp hs, ZeroMemClass.coe_zero, map_zero,
          LinearMap.zero_apply]
    · exact horth q _ _ _ (SetLike.coe_mem _) (hφ j) fun h =>
        hj (h2 _ _ h).symm
  rw [← DirectSum.sum_support_decompose 𝒱 (d_dual l)]
  refine Submodule.sum_mem _ fun q _ => ?_
  by_cases hq : q = (deg l : ZMod 2)
  · exact hq ▸ SetLike.coe_mem _
  · rw [hzero q hq]
    exact zero_mem _

/-- If the pairing of a filtered admissible substitution is symmetric up to the parity sign on the
basis, it is so for a basis vector and a dual basis vector. -/
theorem pairing_dual_swap {A V L M_Y : Type*}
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
    (hB : ∀ j k, B (φ j) (φ k) =
      (-1 : ℂ) ^ ((deg j : ZMod 2).val * (deg k : ZMod 2).val) * B (φ k) (φ j)) (j l : L) :
    B (φ j) (d_dual l) =
      (-1 : ℂ) ^ ((deg j : ZMod 2).val * (deg l : ZMod 2).val) * B (d_dual l) (φ j) := by
  rw [filteredActualQuantumCoefficientSubstitution.eq_def] at hfil
  obtain ⟨_, _, _, _, _, _, _, hφ, _, horth, hdual, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hfil
  have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  have h : ∀ y : V, B (φ j) y =
      (-1 : ℂ) ^ ((deg j : ZMod 2).val * (deg j : ZMod 2).val) * B y (φ j) := by
    intro y
    refine DFunLike.congr_fun (f := B (φ j))
      (g := (-1 : ℂ) ^ ((deg j : ZMod 2).val * (deg j : ZMod 2).val) • LinearMap.flip B (φ j))
      (φ.ext fun k => ?_) y
    rw [LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul, hB j k]
    by_cases hk : (deg k : ZMod 2) = deg j
    · rw [hk]
    · rw [horth _ _ _ _ (hφ k) (hφ j) fun h => hk (h2 _ _ h),
        mul_zero, mul_zero]
  rw [h, hdual]
  split_ifs with hjl
  · rw [hjl]
  · rw [mul_zero, mul_zero]

/-- Multiplication by a class is self-adjoint for the coefficient-extended pairing up to the parity
sign: if the structure constants of a filtered admissible substitution are homogeneous for the parity
and change by the parity sign when their last two indices are exchanged, and the pairing on `V` is
symmetric up to the parity sign on the basis, then the product with `c ⊗ φ i`, where `c` has parity
`s`, can be moved from one side of the pairing to the other, when the first section is twisted by the
sign of its parity against the parity of `c ⊗ φ i`. -/
theorem pairing_star_self_adjoint {A V L M_Y : Type*}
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
    (hc : ∀ i j k, c_eval i j k ∈ 𝒜 ((deg i : ZMod 2) + deg j + deg k))
    (hswap : ∀ i j k, c_eval i j k =
      (-1 : ℤ) ^ ((deg j : ZMod 2).val * (deg k : ZMod 2).val) • c_eval i k j)
    (hB : ∀ j k, B (φ j) (φ k) =
      (-1 : ℂ) ^ ((deg j : ZMod 2).val * (deg k : ZMod 2).val) * B (φ k) (φ j))
    (i : L) (s : ZMod 2) (c : A) (hci : c ∈ 𝒜 s) (tw : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V))
    (htw : ∀ (p : ZMod 2) (x : A) (j : L), x ∈ 𝒜 p → tw (x ⊗ₜ[ℂ] φ j) =
      (-1 : ℤ) ^ ((s + (deg i : ZMod 2)).val * (p + (deg j : ZMod 2)).val) • (x ⊗ₜ[ℂ] φ j))
    (x y : A ⊗[ℂ] V) :
    BA (star (c ⊗ₜ[ℂ] φ i) x) y = BA (tw x) (star (c ⊗ₜ[ℂ] φ i) y) := by
  classical
  have hd := dual_mem_parity hfil
  have hBd := pairing_dual_swap hfil hB
  rw [filteredActualQuantumCoefficientSubstitution.eq_def] at hfil
  obtain ⟨_, _, _, _, _, _, hsuper, hφ, _, _, hdual, hBA, _, _, _, _, _, _, _, _, _, hstar, _, hsum, _⟩ :=
    hfil
  have hsm : ∀ (n : ℕ) (w : A), (-1 : A) ^ n * w = (-1 : ℤ) ^ n • w := fun n w => by
    rw [zsmul_eq_mul]
    push_cast
    rfl
  have hmem : ∀ (n : ℕ) (w : A) (p : ZMod 2), w ∈ 𝒜 p → (-1 : ℤ) ^ n • w ∈ 𝒜 p :=
    fun n w p hw => zsmul_mem hw _
  have hprod : ∀ (j : L) (p : ZMod 2) (x : A), x ∈ 𝒜 p → star (c ⊗ₜ[ℂ] φ i) (x ⊗ₜ[ℂ] φ j) =
      ∑ l, ((-1 : ℤ) ^ ((deg i : ZMod 2).val * p.val) • (c * x * c_eval i j l)) ⊗ₜ[ℂ]
        d_dual l := by
    intro j p x hx
    rw [hstar _ _ _ _ c x (φ i) (φ j) hci hx (hφ i) (hφ j), hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one, hsm, smul_mul_assoc]
  have hsm' : ∀ (n : ℕ) (w : A), w * (-1 : A) ^ n = (-1 : ℤ) ^ n • w := fun n w => by
    rw [((Commute.neg_one_right w).pow_right n).eq, hsm]
  have key : ∀ (j k : L) (p q : ZMod 2) (x y : A), x ∈ 𝒜 p → y ∈ 𝒜 q →
      BA (star (c ⊗ₜ[ℂ] φ i) (x ⊗ₜ[ℂ] φ j)) (y ⊗ₜ[ℂ] φ k) =
        BA (tw (x ⊗ₜ[ℂ] φ j)) (star (c ⊗ₜ[ℂ] φ i) (y ⊗ₜ[ℂ] φ k)) := by
    intro j k p q x y hx hy
    have hL : ∀ l, BA (((-1 : ℤ) ^ ((deg i : ZMod 2).val * p.val) • (c * x * c_eval i j l)) ⊗ₜ[ℂ]
        d_dual l) (y ⊗ₜ[ℂ] φ k) = if k = l then (-1 : ℤ) ^ ((deg l : ZMod 2).val * q.val) •
          (-1 : ℤ) ^ ((deg i : ZMod 2).val * p.val) • (c * x * c_eval i j l * y) else 0 := by
      intro l
      rw [hBA _ q _ _ _ y _ (φ k) (hmem _ _ _ (SetLike.mul_mem_graded
        (SetLike.mul_mem_graded hci hx) (hc i j l))) hy (hd l) (hφ k), hdual, hsm]
      split_ifs with h
      · rw [map_one, mul_one, smul_mul_assoc]
      · rw [map_zero, mul_zero, smul_zero]
    have hR : ∀ l, BA (x ⊗ₜ[ℂ] φ j) (((-1 : ℤ) ^ ((deg i : ZMod 2).val * q.val) •
        (c * y * c_eval i k l)) ⊗ₜ[ℂ] d_dual l) = if j = l then
          (-1 : ℤ) ^ ((deg j : ZMod 2).val *
            (s + q + ((deg i : ZMod 2) + deg k + deg l)).val) •
          (-1 : ℤ) ^ ((deg j : ZMod 2).val * (deg l : ZMod 2).val) •
          (-1 : ℤ) ^ ((deg i : ZMod 2).val * q.val) • (x * (c * y * c_eval i k l)) else 0 := by
      intro l
      rw [hBA p _ _ _ x _ (φ j) (d_dual l) hx (hmem _ _ _ (SetLike.mul_mem_graded
        (SetLike.mul_mem_graded hci hy) (hc i k l))) (hφ j) (hd l),
        hBd j l, hdual, hsm]
      split_ifs with h
      · rw [mul_one, map_pow, map_neg, map_one, hsm', mul_smul_comm]
      · rw [mul_zero, map_zero, mul_zero, smul_zero]
    rw [htw p x j hx, map_zsmul, AddMonoidHom.zsmul_apply, hprod j p x hx, hprod k q y hy,
      map_sum (BA (x ⊗ₜ[ℂ] φ j)), map_sum BA,
      AddMonoidHom.finsetSum_apply, Finset.sum_congr rfl fun l _ => hL l,
      Finset.sum_congr rfl fun l _ => hR l, Finset.sum_ite_eq, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ k), ite_eq_left (Finset.mem_univ j)]
    have e1 : c_eval i k j * y = (-1 : ℤ) ^ (((deg i : ZMod 2) + deg k + deg j).val * q.val) •
        (y * c_eval i k j) := by
      rw [hsuper _ _ _ _ (hc i k j) hy, hsm]
    have e2 : x * c = (-1 : ℤ) ^ (p.val * s.val) • (c * x) := by
      rw [hsuper _ _ _ _ hx hci, hsm]
    rw [hswap i j k, mul_smul_comm, smul_mul_assoc, mul_assoc (c * x), e1, mul_smul_comm,
      ← mul_assoc (c * x), ← mul_assoc x, ← mul_assoc x, e2, smul_mul_assoc, smul_mul_assoc]
    simp only [smul_smul, ← pow_add]
    refine congrArg (· • _) (neg_one_pow_congr ?_)
    generalize ((deg i : ℤ) : ZMod 2) = i'
    generalize ((deg j : ℤ) : ZMod 2) = j'
    generalize ((deg k : ℤ) : ZMod 2) = k'
    generalize p = p'
    generalize q = q'
    generalize s = s'
    revert i' j' k' p' q' s'
    decide
  -- Both sides are additive, so it is enough to compare them on homogeneous tensors.
  have h1 : ∀ (q : ZMod 2) (y : A) (k : L), y ∈ 𝒜 q → ∀ x : A ⊗[ℂ] V,
      BA (star (c ⊗ₜ[ℂ] φ i) x) (y ⊗ₜ[ℂ] φ k) =
        BA (tw x) (star (c ⊗ₜ[ℂ] φ i) (y ⊗ₜ[ℂ] φ k)) :=
    fun q y k hy x => DFunLike.congr_fun (addMonoidHom_ext_homogeneous_tmul 𝒜 φ
      ((BA.comp (star (c ⊗ₜ[ℂ] φ i))).flip (y ⊗ₜ[ℂ] φ k))
      ((BA.flip (star (c ⊗ₜ[ℂ] φ i) (y ⊗ₜ[ℂ] φ k))).comp tw) fun p x j hx => key j k p q x y hx hy) x
  exact DFunLike.congr_fun (addMonoidHom_ext_homogeneous_tmul 𝒜 φ (BA (star (c ⊗ₜ[ℂ] φ i) x))
    ((BA (tw x)).comp (star (c ⊗ₜ[ℂ] φ i))) fun q y k hy => h1 q y k hy x) y

/-- Multiplication by an even class is self-adjoint for the coefficient-extended pairing: if the
structure constants of a filtered admissible substitution are homogeneous for the parity and change
by the parity sign when their last two indices are exchanged, and the pairing on `V` is symmetric
up to the parity sign on the basis, then the product with `c ⊗ φ i`, where `c` has the parity of `φ i`, can be
moved from one side of the pairing to the other. -/
theorem pairing_star_even_self_adjoint {A V L M_Y : Type*}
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
    (hc : ∀ i j k, c_eval i j k ∈ 𝒜 ((deg i : ZMod 2) + deg j + deg k))
    (hswap : ∀ i j k, c_eval i j k =
      (-1 : ℤ) ^ ((deg j : ZMod 2).val * (deg k : ZMod 2).val) • c_eval i k j)
    (hB : ∀ j k, B (φ j) (φ k) =
      (-1 : ℂ) ^ ((deg j : ZMod 2).val * (deg k : ZMod 2).val) * B (φ k) (φ j))
    (i : L) (c : A) (hci : c ∈ 𝒜 (deg i : ZMod 2)) (x y : A ⊗[ℂ] V) :
    BA (star (c ⊗ₜ[ℂ] φ i) x) y = BA x (star (c ⊗ₜ[ℂ] φ i) y) :=
  pairing_star_self_adjoint hfil hc hswap hB i _ c hci (AddMonoidHom.id _) (fun p x j _ => by
    have h : ((deg i : ZMod 2) + (deg i : ZMod 2)) = 0 := CharTwo.add_self_eq_zero _
    rw [h, ZMod.val_zero, zero_mul, pow_zero, one_smul, AddMonoidHom.id_apply]) x y

end HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution
