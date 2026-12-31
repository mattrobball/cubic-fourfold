module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkNormalMonomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkProfile
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.monotone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkNormalMonomial.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkProfile.apply.api
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Vector.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Data.Fintype.Fin

public section

open scoped TensorProduct

namespace HodgeAtoms

variable {A : Type*} [Ring A] [Algebra ℂ A] (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜]

/-- An even element of a supercommutative algebra commutes with every element. -/
theorem superEven_commute
    (hsc : ∀ (i j : ZMod 2) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
      x * y = (-1 : A) ^ (i.val * j.val) * (y * x))
    {x : A} (hx : x ∈ 𝒜 0) (y : A) : x * y = y * x := by
  induction y using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => rw [mul_zero, zero_mul]
  | @homogeneous j m =>
    have h := hsc 0 j x m hx m.2
    rw [ZMod.val_zero, zero_mul, pow_zero, one_mul] at h
    exact h
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]

/-- An odd element of a supercommutative complex algebra has square zero. -/
theorem superOdd_mul_self
    (hsc : ∀ (i j : ZMod 2) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
      x * y = (-1 : A) ^ (i.val * j.val) * (y * x))
    {x : A} (hx : x ∈ 𝒜 1) : x * x = 0 := by
  have h := hsc 1 1 x x hx hx
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rw [h1, one_mul, pow_one, neg_one_mul] at h
  have h2 : (2 : ℂ) • (x * x) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  have h3 : x * x = (2 : ℂ)⁻¹ • ((2 : ℂ) • (x * x)) := by
    rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [h3, h2, smul_zero]

/-- The algebra map from the superpolynomial algebra with given supercommuting images of the
generators: `τ^j ↦ u j`, where `u j` has the parity of `w j`. -/
theorem superEvaluation_exists
    (hsc : ∀ (i j : ZMod 2) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
      x * y = (-1 : A) ^ (i.val * j.val) * (y * x))
    {J : Type*} (w : J → ℤ) (u : J → A) (hu : ∀ j, u j ∈ 𝒜 ((w j : ℤ) : ZMod 2)) :
    ∃ ev : BulkSuperPolynomialAlgebra ℂ w →ₐ[ℂ] A, ∀ j, ev (bulkGenerator ℂ w j) = u j := by
  classical
  have heven (j : {j : J // Even (w j)}) : u j.1 ∈ 𝒜 0 := by
    have h := hu j.1
    rwa [(ZMod.intCast_eq_zero_iff_even).mpr j.2] at h
  have hodd (j : {j : J // Odd (w j)}) : u j.1 ∈ 𝒜 1 := by
    have h := hu j.1
    rwa [(ZMod.intCast_eq_one_iff_odd).mpr j.2] at h
  let f₀ : MvPolynomial {j : J // Even (w j)} ℂ →ₐ[ℂ] Subalgebra.center ℂ A :=
    MvPolynomial.aeval fun j => ⟨u j.1, Subalgebra.mem_center_iff.mpr fun b =>
      (superEven_commute 𝒜 hsc (heven j) b).symm⟩
  let l : ({j : J // Odd (w j)} →₀ ℂ) →ₗ[ℂ] A :=
    Finsupp.linearCombination ℂ fun j => u j.1
  have hl (v : {j : J // Odd (w j)} →₀ ℂ) : l v ∈ 𝒜 1 := by
    rw [Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hodd j)
  let f₁ : ExteriorAlgebra ℂ ({j : J // Odd (w j)} →₀ ℂ) →ₐ[ℂ] A :=
    ExteriorAlgebra.lift ℂ ⟨l, fun v => superOdd_mul_self 𝒜 hsc (hl v)⟩
  refine ⟨Algebra.TensorProduct.lift ((Subalgebra.center ℂ A).val.comp f₀) f₁ fun p q =>
    (Subalgebra.mem_center_iff.mp (f₀ p).2 (f₁ q)).symm, fun j => ?_⟩
  rw [bulkGenerator_def]
  split_ifs with h
  · refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
    rw [map_one, mul_one, AlgHom.comp_apply, MvPolynomial.aeval_X]
    rfl
  · refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
    rw [map_one, one_mul, ExteriorAlgebra.lift_ι_apply]
    show Finsupp.linearCombination ℂ (fun j : {j : J // Odd (w j)} => u j.1) _ = _
    rw [Finsupp.linearCombination_single, one_smul]

section Words

variable {J : Type*} [LinearOrder J] [Fintype J]

/-- The increasing word with `I j` letters `j`. -/
private def sortedWord (I : J → ℕ) : List J :=
  ((Finset.univ : Finset J).sort (· ≤ ·)).flatMap fun j => List.replicate (I j) j

private theorem prod_map_replicate {M : Type*} [Monoid M] (f : J → M) (I : J → ℕ) (l : List J) :
    ((l.flatMap fun j => List.replicate (I j) j).map f).prod = (l.map fun j => f j ^ I j).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons, List.prod_cons,
      List.map_replicate, List.prod_replicate]

private theorem sortedWord_pairwise (I : J → ℕ) : (sortedWord I).Pairwise (· ≤ ·) := by
  unfold sortedWord
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
  refine ((Finset.univ : Finset J).pairwise_sort (· ≤ ·)).imp fun {a b} hab x hx y hy => ?_
  rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
  exact hab

private theorem sortedWord_count (I : J → ℕ) (j : J) : (sortedWord I).count j = I j := by
  unfold sortedWord
  rw [List.count_flatMap]
  have h : (List.count j ∘ fun i => List.replicate (I i) i) = fun i => if i = j then I i else 0 := by
    funext i
    rw [Function.comp_apply, List.count_replicate]
    by_cases hij : i = j <;> simp [hij]
  rw [h, ← List.sum_toFinset _ ((Finset.univ : Finset J).sort_nodup (· ≤ ·)), Finset.sort_toFinset,
    Finset.sum_ite_eq' Finset.univ j, ]
  simp

private theorem sortedWord_profile (I : J → ℕ) : bulkProfile (sortedWord I).get = I := by
  classical
  funext j
  rw [bulkProfile_apply]
  exact (List.Vector.count_toList j ⟨sortedWord I, rfl⟩).symm.trans (sortedWord_count I j)

/-- A normal monomial of the superpolynomial algebra is the product of the powers of the
generators in increasing order. -/
theorem bulkNormalMonomial_eq_prod (w : J → ℤ) (I : J → ℕ) (hI : ∀ j, Odd (w j) → I j ≤ 1) :
    bulkNormalMonomial ℂ w I =
      (((Finset.univ : Finset J).sort (· ≤ ·)).map fun j => bulkGenerator ℂ w j ^ I j).prod := by
  have h := (bulk_coefficient_finiteness (M := PUnit.{1}) (fun _ => 0) rfl
    (fun _ _ => (add_zero _).symm) (fun _ => le_rfl) (fun _ => Set.toFinite _) w
    (fun _ _ _ => 0) (fun _ _ _ => 1) I hI).1 _ (sortedWord I).get (sortedWord_profile I)
  rw [bulkKoszulSign_of_monotone w _ fun a b hab =>
    (sortedWord_pairwise I).sortedLE.monotone_get hab.le, Int.cast_one, one_smul] at h
  rw [← h, ← prod_map_replicate]
  congr 1
  exact List.ofFn_comp' _ _ |>.trans (by rw [List.ofFn_get]; rfl)

/-- An ordered product of generators is the Koszul sign times the normal monomial of its
profile. -/
theorem prod_bulkGenerator_eq (w : J → ℤ) (I : J → ℕ) (hI : ∀ j, Odd (w j) → I j ≤ 1)
    (m : ℕ) (ℓ : Fin m → J) (hℓ : bulkProfile ℓ = I) :
    (List.ofFn fun i => bulkGenerator ℂ w (ℓ i)).prod =
      (bulkKoszulSign w ℓ : ℂ) • bulkNormalMonomial ℂ w I :=
  (bulk_coefficient_finiteness (M := PUnit.{1}) (fun _ => 0) rfl
    (fun _ _ => (add_zero _).symm) (fun _ => le_rfl) (fun _ => Set.toFinite _) w
    (fun _ _ _ => 0) (fun _ _ _ => 1) I hI).1 m ℓ hℓ

end Words

end HodgeAtoms
