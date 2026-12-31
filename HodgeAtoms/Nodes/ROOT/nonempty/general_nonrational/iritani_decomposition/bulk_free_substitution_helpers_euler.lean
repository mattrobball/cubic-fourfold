module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis

public section

open scoped TensorProduct Classical

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" d "]" =>
  (MvPolynomial EvenIdx[d] ℂ ⊗[ℂ] ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))
local notation "OddBasis[" d "]" => Module.Basis.ExteriorAlgebra
  (Finsupp.basisSingleOne : Module.Basis OddIdx[d] ℂ (OddIdx[d] →₀ ℂ))
local notation "BulkBasis[" d "]" =>
  Module.Basis.tensorProduct (MvPolynomial.basisMonomials EvenIdx[d] ℂ) OddBasis[d]

variable {d : {a : ℕ // 0 < a} → ℕ}

/-- Every bulk basis monomial is a product of bulk generators, and the empty product belongs only
to the constant monomial. -/
private theorem exists_bulkWord (mb : BulkIndex[d]) :
    ∃ L : List {a : ℕ // 0 < a}, (L.map (natBulkGenerator ℂ d)).prod = BulkBasis[d] mb ∧
      (mb ≠ (0, ∅) → L ≠ []) := by
  let W : Submonoid BulkPoly[d] := Submonoid.closure (Set.range (natBulkGenerator ℂ d))
  have heven : ∀ m : EvenIdx[d] →₀ ℕ,
      (MvPolynomial.monomial m (1 : ℂ)) ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ)) ∈ W := by
    intro m
    have h : (MvPolynomial.monomial m (1 : ℂ)) ∈ W.comap
        (Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ) (A := MvPolynomial EvenIdx[d] ℂ)
          (B := ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))) := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul]
      refine Submonoid.prod_mem _ fun i _ => Submonoid.pow_mem _ ?_ _
      exact Submonoid.subset_closure ⟨i.1, natBulkGenerator_of_even ℂ d i.1 i.2⟩
    exact h
  have hodd : ∀ F : Finset OddIdx[d], (1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
      OddBasis[d] F ∈ W := by
    intro F
    have hgen : ∀ j : OddIdx[d], ExteriorAlgebra.ι ℂ
        ((Finsupp.basisSingleOne : Module.Basis OddIdx[d] ℂ (OddIdx[d] →₀ ℂ)) j) ∈ W.comap
          (Algebra.TensorProduct.includeRight (R := ℂ) (A := MvPolynomial EvenIdx[d] ℂ)
            (B := ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))) := by
      intro j
      rw [Finsupp.coe_basisSingleOne]
      exact Submonoid.subset_closure ⟨j.1, natBulkGenerator_of_odd ℂ d j.1 j.2⟩
    have h : OddBasis[d] F ∈ W.comap
        (Algebra.TensorProduct.includeRight (R := ℂ) (A := MvPolynomial EvenIdx[d] ℂ)
          (B := ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))) := by
      rw [ExteriorAlgebra.basis_apply]
      change ExteriorAlgebra.ιMulti ℂ _ _ ∈ _
      rw [ExteriorAlgebra.ιMulti_apply]
      refine Submonoid.list_prod_mem _ fun t ht => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
      exact hgen _
    exact h
  have hmem : BulkBasis[d] mb ∈ W := by
    rw [Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials]
    have := W.mul_mem (heven mb.1) (hodd mb.2)
    rwa [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at this
  obtain ⟨l, hl, hprod⟩ := Submonoid.exists_list_of_mem_closure hmem
  choose! g hg using hl
  refine ⟨l.map g, ?_, ?_⟩
  · rw [List.map_map, ← hprod]
    exact congrArg List.prod (List.map_congr_left hg |>.trans (List.map_id l))
  · intro hmb hnil
    rw [List.map_eq_nil_iff] at hnil
    subst hnil
    refine hmb ((BulkBasis[d]).injective (hprod.symm.trans ?_))
    have hempty : OddBasis[d] ∅ = 1 := by
      rw [ExteriorAlgebra.basis_apply]
      exact ExteriorAlgebra.ιMulti_zero_apply _
    rw [Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials, hempty]
    rfl

/-- Bulk generators commute, except that two odd ones anticommute. -/
private theorem natBulkGenerator_mul_swap (k l : {a : ℕ // 0 < a}) :
    natBulkGenerator ℂ d k *
        (if Odd (d k) then (-1 : ℂ) ^ d l • natBulkGenerator ℂ d l else natBulkGenerator ℂ d l) =
      natBulkGenerator ℂ d l * natBulkGenerator ℂ d k := by
  rcases Nat.even_or_odd (d k) with hk | hk <;> rcases Nat.even_or_odd (d l) with hl | hl
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr hk), natBulkGenerator_of_even ℂ d k hk,
      natBulkGenerator_of_even ℂ d l hl, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_comm (MvPolynomial.X _)]
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr hk), natBulkGenerator_of_even ℂ d k hk,
      natBulkGenerator_of_odd ℂ d l hl, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, one_mul]
  · rw [ite_eq_left hk, natBulkGenerator_of_odd ℂ d k hk, natBulkGenerator_of_even ℂ d l hl,
      Even.neg_one_pow hl, one_smul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, one_mul]
  · rw [ite_eq_left hk, natBulkGenerator_of_odd ℂ d k hk, natBulkGenerator_of_odd ℂ d l hl,
      Odd.neg_one_pow hl, ← TensorProduct.tmul_smul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_smul_comm, neg_one_smul]
    exact congrArg _ (neg_eq_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap _ _))

section Euler

variable {T : Type} [Ring T] [Algebra ℂ T] {σ : T → T} {D : T →ₗ[ℂ] T}
  {β : {a : ℕ // 0 < a} → T} {k : {a : ℕ // 0 < a}}

/-- The operator `b_k ∂_k` multiplies a word in the bulk coordinates by the number of times `b_k`
occurs in it. -/
private theorem mul_derivative_word (hmul : ∀ f g, D (f * g) = D f * g + σ f * D g)
    (hone : D 1 = 0) (hβ : ∀ l, D (β l) = if k = l then 1 else 0)
    (hswap : ∀ l, β k * σ (β l) = β l * β k) (L : List {a : ℕ // 0 < a}) :
    β k * D (L.map β).prod = ((L.count k : ℕ) : ℂ) • (L.map β).prod := by
  induction L with
  | nil => simp [hone]
  | cons l L ih =>
    rw [List.map_cons, List.prod_cons, hmul, hβ, mul_add, ← mul_assoc, ← mul_assoc, hswap,
      mul_assoc (β l), ih, mul_smul_comm]
    by_cases hkl : k = l
    · subst hkl
      rw [ite_eq_left rfl, mul_one, List.count_cons_self, Nat.cast_add, Nat.cast_one, add_smul,
        one_smul, add_comm]
    · rw [ite_eq_right hkl, mul_zero, zero_mul, zero_add, List.count_cons_of_ne (Ne.symm hkl)]

end Euler

/-- Let `ι` be a homomorphism from cone-and-bulk polynomials to `T`, and let `D k` be left
super-derivatives in the bulk coordinates which vanish on the scalars and on the curve monomials.
There are numbers `N k mb`, for every nonconstant bulk monomial `mb` not all zero, such that the
coefficient of `b_k (D k y)` at `mb` and any curve class is `N k mb` times the one of `y`. -/
theorem exists_exponent_coefficient_mul_derivative_eq {S : Type} [CommRing S] [Algebra ℂ S]
    {C : Type} [AddCommMonoid C] {T : Type} [Ring T] [Algebra ℂ T]
    (ι : ((S ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ] BulkPoly[d]) →ₐ[ℂ] T) (σ : T → T)
    (D : {a : ℕ // 0 < a} → T →ₗ[ℂ] T) (β : {a : ℕ // 0 < a} → T)
    (hι : ∀ l, ι (1 ⊗ₜ[ℂ] natBulkGenerator ℂ d l) = β l)
    (hmul : ∀ k f g, D k (f * g) = D k f * g + (if Odd (d k) then σ f else f) * D k g)
    (hs : ∀ k (f : S), D k (ι ((f ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1)) = 0)
    (hQ : ∀ k c, D k (ι ((1 ⊗ₜ[ℂ] AddMonoidAlgebra.single c 1) ⊗ₜ[ℂ] 1)) = 0)
    (hβ : ∀ k l, D k (β l) = if k = l then 1 else 0)
    (hσ : ∀ l, σ (β l) = (-1 : ℂ) ^ d l • β l) :
    ∃ N : {a : ℕ // 0 < a} → BulkIndex[d] → ℕ, (∀ mb ≠ (0, ∅), ∃ k, N k mb ≠ 0) ∧
      ∀ (k : {a : ℕ // 0 < a}) (c : C) (mb : BulkIndex[d]) (κ : T →ₗ[ℂ] S),
        (∀ p, κ (ι p) = coneTensorCoefficient (R := ℂ) (S := S) (M := C) d c mb p) →
        ∀ p, κ (β k * D k (ι p)) = (N k mb : ℂ) • κ (ι p) := by
  choose L hL hLne using exists_bulkWord (d := d)
  refine ⟨fun k mb => (L mb).count k, fun mb hmb => ?_, fun k c mb κ hκ => ?_⟩
  · obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ (hLne mb hmb)
    exact ⟨k, (List.count_pos_iff.mpr hk).ne'⟩
  have hone : ∀ k, D k 1 = 0 := fun k => (congrArg (D k) ι.map_one).symm.trans (hs k 1)
  have hswap : ∀ l, β k * (if Odd (d k) then σ (β l) else β l) = β l * β k := by
    intro l
    have h := congrArg (fun y => ι ((1 : S ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ] y))
      (natBulkGenerator_mul_swap (d := d) k l)
    have hm : ∀ x y : BulkPoly[d], ι ((1 : S ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ] (x * y)) =
        ι (1 ⊗ₜ[ℂ] x) * ι (1 ⊗ₜ[ℂ] y) := by
      intro x y
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    simp only [hm, hι] at h
    refine Eq.trans ?_ h
    split_ifs
    · rw [hσ, TensorProduct.tmul_smul, map_smul, hι]
    · rw [hι]
  have hword : ∀ m, ι (1 ⊗ₜ[ℂ] BulkBasis[d] m) = ((L m).map β).prod := by
    intro m
    have h := map_list_prod (ι.comp (Algebra.TensorProduct.includeRight (R := ℂ)
      (A := S ⊗[ℂ] AddMonoidAlgebra ℂ C) (B := BulkPoly[d]))) ((L m).map (natBulkGenerator ℂ d))
    rw [hL, List.map_map] at h
    exact h.trans (congrArg List.prod (List.map_congr_left fun l _ => hι l))
  -- the formula on a basis tensor
  have hbase : ∀ (f : S) (c' : C) (m : BulkIndex[d]),
      κ (β k * D k (ι ((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' 1) ⊗ₜ[ℂ] BulkBasis[d] m))) =
        (((L mb).count k : ℕ) : ℂ) •
          κ (ι ((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' 1) ⊗ₜ[ℂ] BulkBasis[d] m)) := by
    intro f c' m
    have hfact : ι ((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' 1) ⊗ₜ[ℂ] BulkBasis[d] m) =
        ι (1 ⊗ₜ[ℂ] BulkBasis[d] m) * (ι ((f ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1) *
          ι ((1 ⊗ₜ[ℂ] AddMonoidAlgebra.single c' 1) ⊗ₜ[ℂ] 1)) := by
      rw [← map_mul, ← map_mul]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    have hw : D k (ι ((f ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1) *
        ι ((1 ⊗ₜ[ℂ] AddMonoidAlgebra.single c' 1) ⊗ₜ[ℂ] 1)) = 0 := by
      rw [hmul, hs, hQ, zero_mul, mul_zero, add_zero]
    have hN : β k * D k (ι ((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' 1) ⊗ₜ[ℂ] BulkBasis[d] m)) =
        ι ((((L m).count k : ℕ) : ℂ) •
          ((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' 1) ⊗ₜ[ℂ] BulkBasis[d] m)) := by
      rw [map_smul, hfact, hmul, hw, mul_zero, add_zero, ← mul_assoc, hword,
        mul_derivative_word (σ := fun f => if Odd (d k) then σ f else f) (hmul k) (hone k) (hβ k)
          hswap, smul_mul_assoc]
    rw [hN, hκ, hκ, map_smul, coneTensorCoefficient_tmul, Module.Basis.repr_self,
      Finsupp.single_apply]
    by_cases hm : m = mb
    · rw [hm]
    · rw [ite_eq_right hm, zero_smul, smul_zero, smul_zero]
  let A : ((S ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ] BulkPoly[d]) →ₗ[ℂ] S :=
    κ ∘ₗ LinearMap.mulLeft ℂ (β k) ∘ₗ D k ∘ₗ ι.toLinearMap
  let B : ((S ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ] BulkPoly[d]) →ₗ[ℂ] S :=
    (((L mb).count k : ℕ) : ℂ) • (κ ∘ₗ ι.toLinearMap)
  have hAB : A = B := by
    refine TensorProduct.ext (LinearMap.ext fun u => (BulkBasis[d]).ext fun m => ?_)
    show A (u ⊗ₜ[ℂ] BulkBasis[d] m) = B (u ⊗ₜ[ℂ] BulkBasis[d] m)
    induction u using TensorProduct.inductionOn with
    | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, hu, hv]
    | tmul f a =>
      induction a using AddMonoidAlgebra.induction_linear with
      | zero => rw [TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero, map_zero]
      | add a₁ a₂ h₁ h₂ =>
        rw [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, map_add, h₁, h₂]
      | single c' r =>
        have hr : AddMonoidAlgebra.single c' r = r • AddMonoidAlgebra.single c' (1 : ℂ) := by
          simp
        rw [hr, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul, map_smul]
        exact congrArg _ (hbase f c' m)
  exact fun p => LinearMap.congr_fun hAB p

/-- Let `ι` be a homomorphism from cone-and-bulk polynomials to `T`, and let `D k` be left
super-derivatives in the bulk coordinates which vanish on the scalars and on the curve monomials.
For every nonconstant bulk monomial there are an index `k` and a nonzero number `n` such that the
coefficient of `b_k (D k y)` at that monomial is `n` times the one of `y`. -/
theorem exists_coefficient_mul_derivative_eq {S : Type} [CommRing S] [Algebra ℂ S] {C : Type}
    [AddCommMonoid C] {T : Type} [Ring T] [Algebra ℂ T]
    (ι : ((S ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ] BulkPoly[d]) →ₐ[ℂ] T) (σ : T → T)
    (D : {a : ℕ // 0 < a} → T →ₗ[ℂ] T) (β : {a : ℕ // 0 < a} → T)
    (hι : ∀ l, ι (1 ⊗ₜ[ℂ] natBulkGenerator ℂ d l) = β l)
    (hmul : ∀ k f g, D k (f * g) = D k f * g + (if Odd (d k) then σ f else f) * D k g)
    (hs : ∀ k (f : S), D k (ι ((f ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1)) = 0)
    (hQ : ∀ k c, D k (ι ((1 ⊗ₜ[ℂ] AddMonoidAlgebra.single c 1) ⊗ₜ[ℂ] 1)) = 0)
    (hβ : ∀ k l, D k (β l) = if k = l then 1 else 0)
    (hσ : ∀ l, σ (β l) = (-1 : ℂ) ^ d l • β l)
    (c : C) (mb : BulkIndex[d]) (hmb : mb ≠ (0, ∅)) (κ : T →ₗ[ℂ] S)
    (hκ : ∀ p, κ (ι p) = coneTensorCoefficient (R := ℂ) (S := S) (M := C) d c mb p) :
    ∃ (k : {a : ℕ // 0 < a}) (n : ℂ), n ≠ 0 ∧ ∀ p, κ (β k * D k (ι p)) = n • κ (ι p) := by
  obtain ⟨N, hN, h⟩ := exists_exponent_coefficient_mul_derivative_eq ι σ D β hι hmul hs hQ hβ hσ
  obtain ⟨k, hk⟩ := hN mb hmb
  exact ⟨k, N k mb, Nat.cast_ne_zero.mpr hk, h k c mb κ hκ⟩

end HodgeAtoms
