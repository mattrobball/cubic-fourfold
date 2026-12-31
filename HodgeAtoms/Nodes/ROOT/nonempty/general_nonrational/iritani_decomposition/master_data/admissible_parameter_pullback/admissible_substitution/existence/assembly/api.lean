module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.koszul_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.filtered_limits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.super_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.structure_constant_uniqueness

public section

open scoped TensorProduct
open LinearMap (BilinForm)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

namespace HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution

variable {A : Type*} [Ring A] [Algebra ℂ A]
  (grading : ℤ × ZMod 2 → Submodule ℂ A) [GradedRing grading]

/-- The ordered monomial in homogeneous elements is homogeneous of the total bidegree. -/
private theorem monomial_mem {J : Type*} [LinearOrder J] [Fintype J] (d : J → ℤ × ZMod 2)
    (u : J → A) (hu : ∀ j, u j ∈ grading (d j)) (I : J → ℕ) :
    (((Finset.univ : Finset J).sort (· ≤ ·)).map fun j => u j ^ I j).prod ∈
      grading (∑ j, I j • d j) := by
  classical
  have h := SetLike.list_prod_map_mem_graded (A := grading)
    ((Finset.univ : Finset J).sort (· ≤ ·)) (fun j => I j • d j) (fun j => u j ^ I j)
    fun j _ => SetLike.pow_mem_graded (I j) (hu j)
  rwa [← List.sum_toFinset _ ((Finset.univ : Finset J).sort_nodup (· ≤ ·)),
    Finset.sort_toFinset] at h

/-- Existence of the filtered evaluation of quantum structure constants at a parameter: for a
homogeneous parameter `u` whose divisor coordinates are a constant plus an element with powers
tending to zero, homogeneous coefficients, and only finitely many terms outside each level of the
filtration, all the auxiliary data of the filtered substitution exist. -/
theorem filteredActualQuantumCoefficientSubstitution_exists
    {V L M_Y : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype L] [LinearOrder L] [DecidableEq L] [CommMonoid M_Y]
    [SupercommutativeAlgebra A grading]
    (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal A) (φ : Module.Basis L ℂ V) (l₀ : L) (deg : L → ℤ)
    (B : BilinForm ℂ V) (d_dual : L → V)
    (pair : {l : L // l ≠ l₀ ∧ deg l = 2} → M_Y → ℂ) (c_Y : M_Y → A)
    (a : L → L → L → M_Y → ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) → ℂ)
    (u : L → A)
    (hanti : Antitone F)
    (hsep : ∀ x : A, (∀ n, x ∈ F n) → x = 0)
    (hcomp : ∀ w : ℤ, TauCeti.IsCompleteFiltration (fun n =>
      ((F n).restrictScalars ℂ).comap (⨆ p : ZMod 2, grading (w, p)).subtype))
    (hhom : ∀ m x, x ∈ F m → ∀ i, ((DirectSum.decompose grading x i : grading i) : A) ∈ F m)
    (hdeg₀ : deg l₀ = 0)
    (hpar : ∀ (d : ℤ) (p : ZMod 2) (x : A), x ∈ grading (d, p) → x ∈ 𝒜 p)
    (hsc : ∀ (i j : ZMod 2) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
      x * y = (-1 : A) ^ (i.val * j.val) * (y * x))
    (hB : B.Nondegenerate)
    (hBpar : ∀ i j : L, (deg i : ZMod 2) + (deg j : ZMod 2) ≠ 0 → B (φ i) (φ j) = 0)
    (hdual : ∀ i j : L, B (d_dual i) (φ j) = if j = i then 1 else 0)
    (degC : M_Y → ℤ) (hc : ∀ c, c_Y c ∈ grading (degC c, 0))
    (hadeg : ∀ i j k, ∃ e : ℤ × ZMod 2, ∀ c P, a i j k c P ≠ 0 →
      (degC c, (0 : ZMod 2)) +
        ∑ l : {l : L // l ≠ l₀ ∧ deg l ≠ 2}, P l • (2 - deg l.1, (deg l.1 : ZMod 2)) = e)
    (hu : ∀ l, u l ∈ grading (2 - deg l, (deg l : ZMod 2)))
    (hdiv : ∀ l : {l : L // l ≠ l₀ ∧ deg l = 2}, ∃ (h : ℂ) (v : A),
      u l.1 = algebraMap ℂ A h + v ∧ ∀ m, ∃ N, ∀ n ≥ N, v ^ n ∈ F m)
    (hterm : ∀ i j k m, {p : M_Y × ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) |
      a i j k p.1 p.2 ≠ 0 ∧ c_Y p.1 *
        (((Finset.univ : Finset {l : L // l ≠ l₀ ∧ deg l ≠ 2}).sort (· ≤ ·)).map
          (fun l => (u l.1) ^ (p.2 l))).prod ∉ F m}.Finite) :
    ∃ (𝒱 : ZMod 2 → Submodule ℂ V) (_ : DirectSum.Decomposition 𝒱)
      (BA : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ A)
      (h : {l : L // l ≠ l₀ ∧ deg l = 2} → ℂ) (v : {l : L // l ≠ l₀ ∧ deg l = 2} → A)
      (u' : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → A) (exp_v : M_Y → A) (c_eval : L → L → L → A)
      (star : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V)),
      filteredActualQuantumCoefficientSubstitution grading 𝒜 𝒱 F φ l₀ deg B d_dual BA pair c_Y a
        u h v u' exp_v c_eval star := by
  classical
  have halg (c : ℂ) : algebraMap ℂ A c ∈ grading (0, 0) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (SetLike.GradedOne.one_mem (A := grading))
  obtain ⟨𝒱, dec𝒱, hφ𝒱, h𝒱⟩ := basisParityDecomposition_exists φ fun l => (deg l : ZMod 2)
  obtain ⟨BA, hBA, hBA1⟩ := koszulPairing_exists 𝒜 φ (fun l => (deg l : ZMod 2)) 𝒱 h𝒱 B
  choose h v huv hvnil using hdiv
  have hv (l : {l : L // l ≠ l₀ ∧ deg l = 2}) : v l ∈ grading (0, 0) := by
    have h1 := hu l.1
    rw [l.2.2] at h1
    have h2 := Submodule.sub_mem _ (show u l.1 ∈ grading (0, 0) from h1) (halg (h l))
    rwa [huv l, add_sub_cancel_left] at h2
  have hvcent (l : {l : L // l ≠ l₀ ∧ deg l = 2}) (y : A) : Commute (v l) y :=
    superEven_commute 𝒜 hsc (hpar 0 0 _ (hv l)) y
  have hexp (c : M_Y) := filteredExp_exists grading F hanti hcomp hhom
    (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, pair l c • v l)
    (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hv l))
    fun m => powTendsto_sum Finset.univ (fun l => pair l c) v hvcent (F m) fun l => hvnil l m
  choose exp_v hexpmem hexplim using hexp
  let u' : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → A := fun l => u l.1
  let mon (P : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) : A :=
    (((Finset.univ : Finset {l : L // l ≠ l₀ ∧ deg l ≠ 2}).sort (· ≤ ·)).map
      (fun l => (u' l) ^ (P l))).prod
  let t (i j k : L) (p : M_Y × ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ)) : A :=
    (a i j k p.1 p.2 *
      Complex.exp (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, pair l p.1 * h l)) •
      (c_Y p.1 * exp_v p.1 * mon p.2)
  have hmon (P : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) :
      mon P ∈ grading (∑ l, P l • (2 - deg l.1, (deg l.1 : ZMod 2))) :=
    monomial_mem grading _ u' (fun l => hu l.1) P
  have htmem (i j k : L) (p : M_Y × ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ)) :
      t i j k p ∈ grading (hadeg i j k).choose := by
    by_cases h0 : a i j k p.1 p.2 = 0
    · show (a i j k p.1 p.2 * _) • _ ∈ _
      rw [h0, zero_mul, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ ?_
      have h1 := SetLike.mul_mem_graded (SetLike.mul_mem_graded (hc p.1) (hexpmem p.1)) (hmon p.2)
      rw [show ((degC p.1, (0 : ZMod 2)) + ((0 : ℤ), (0 : ZMod 2))) = (degC p.1, 0) from
        add_zero _, (hadeg i j k).choose_spec p.1 p.2 h0] at h1
      exact h1
  have htfin (i j k : L) (m : ℕ) : {p | t i j k p ∉ F m}.Finite := by
    refine (hterm i j k m).subset fun p hp => ?_
    have ha : a i j k p.1 p.2 ≠ 0 := fun h0 => hp (by
      show (a i j k p.1 p.2 * _) • _ ∈ _
      rw [h0, zero_mul, zero_smul]
      exact (F m).zero_mem)
    refine ⟨ha, fun hcm => hp ?_⟩
    change c_Y p.1 * mon p.2 ∈ F m at hcm
    show (_ : ℂ) • (c_Y p.1 * exp_v p.1 * mon p.2) ∈ _
    rw [superEven_commute 𝒜 hsc (hpar _ 0 _ (hc p.1)) (exp_v p.1), mul_assoc,
      Algebra.smul_def]
    exact (F m).mul_mem_left _ ((F m).mul_mem_left _ hcm)
  have hev (i j k : L) := filteredSum_exists grading F hanti hcomp hhom _ (t i j k)
    (htmem i j k) (htfin i j k)
  choose c_eval hcemem hcelim using hev
  obtain ⟨star, hstar, hstarb⟩ := koszulProduct_exists 𝒜 φ (fun l => (deg l : ZMod 2)) 𝒱 h𝒱
    fun i j => ∑ k : L, c_eval i j k • ((1 : A) ⊗ₜ[ℂ] d_dual k)
  have hBeven : ∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j → i + j ≠ 0 → B x y = 0 := by
    intro i j x y hx hy hij
    rw [← LinearMap.sum_repr_mul_repr_mul φ φ x y]
    refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun k hk => ?_
    show φ.repr x l • φ.repr y k • B (φ l) (φ k) = 0
    rw [hBpar l k (by
      rw [h𝒱 i x hx l (Finsupp.mem_support_iff.mp hl), h𝒱 j y hy k (Finsupp.mem_support_iff.mp hk)]
      exact hij), smul_zero, smul_zero]
  have hpairing (i j k : L) :
      BA (star (1 ⊗ₜ[ℂ] φ i) (1 ⊗ₜ[ℂ] φ j)) (1 ⊗ₜ[ℂ] φ k) = c_eval i j k := by
    rw [hstarb, map_sum, AddMonoidHom.finsetSum_apply, Finset.sum_eq_single k]
    · rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, hBA1, hdual, ite_eq_left rfl, map_one,
        mul_one]
    · intro l _ hl
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, hBA1, hdual, ite_eq_right hl.symm,
        map_zero, mul_zero]
    · exact fun hk => absurd (Finset.mem_univ k) hk
  obtain ⟨ev, hevgen⟩ := superEvaluation_exists 𝒜 hsc
    (fun l : {l : L // l ≠ l₀ ∧ deg l ≠ 2} => deg l.1) u' fun l => hpar _ _ _ (hu l.1)
  have hevnorm (I : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ)
      (hI : ∀ j : {l : L // l ≠ l₀ ∧ deg l ≠ 2}, Odd (deg j.1) → I j ≤ 1) :
      ev (bulkNormalMonomial ℂ (fun l : {l : L // l ≠ l₀ ∧ deg l ≠ 2} => deg l.1) I) = mon I := by
    rw [bulkNormalMonomial_eq_prod _ I hI, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun l _ => ?_)
    rw [Function.comp_apply, map_pow, hevgen]
  have hevword (m : ℕ) (ℓ : Fin m → {l : L // l ≠ l₀ ∧ deg l ≠ 2}) :
      ev ((List.ofFn fun b => bulkGenerator ℂ
        (fun l : {l : L // l ≠ l₀ ∧ deg l ≠ 2} => deg l.1) (ℓ b)).prod) =
        (List.ofFn fun b => u' (ℓ b)).prod := by
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun b => ?_))
    exact hevgen (ℓ b)
  refine ⟨𝒱, dec𝒱, BA, h, v, u', exp_v, c_eval, star, ?_⟩
  unfold filteredActualQuantumCoefficientSubstitution
  refine ⟨hanti, halg, hsep, hcomp, hdeg₀, hpar, hsc, hφ𝒱, hB, hBeven, hdual, hBA,
    fun l => ⟨φ.constr_basis ℂ u l, hu l⟩, fun l => ⟨huv l, hv l⟩, fun l => ⟨rfl, hu l.1⟩,
    fun l m => hvnil l m, hexpmem, hexplim, ⟨ev.toLinearMap, map_one ev, fun P Q => map_mul ev P Q,
      hevgen, hevword, hevnorm, fun m ℓ I hI hℓ => ?_⟩, htfin,
    fun i j k m S hS => hcelim i j k m S hS, hstar, hpairing, hstarb, fun star' hs' hp' => ?_⟩
  · have h1 := congrArg ev (prod_bulkGenerator_eq
      (fun l : {l : L // l ≠ l₀ ∧ deg l ≠ 2} => deg l.1) I hI m ℓ hℓ)
    rw [hevword, map_smul, hevnorm I hI, Int.cast_smul_eq_zsmul] at h1
    exact h1
  · exact (structure_constant_uniqueness 𝒜 hsc 𝒱 φ (fun l => (deg l : ZMod 2)) hφ𝒱 B hB hBeven
      d_dual hdual BA hBA c_eval star' star hs' hstar hp' hpairing).2.2

end HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution
