module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_euler
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.bulk_weight_derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.degreewiseCompletionLevelLift_continuous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_dense_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.degreewise_completion_separately_continuous_mul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_coefficient_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

public noncomputable section

open scoped TensorProduct Classical
open CategoryTheory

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

/-- Multiplicity of a bulk coordinate in a bulk monomial. -/
def bulkMult (d : {a : ℕ // 0 < a} → ℕ)
    (k : {a : ℕ // 0 < a}) (mb : BulkIndex[d]) : ℕ :=
  if hk : Even (d k) then mb.1 ⟨k, hk⟩
  else if hko : Odd (d k) then
    (if (⟨k, hko⟩ : OddIdx[d]) ∈ mb.2 then 1 else 0)
  else 0

/-- An explicit word in the bulk coordinates whose product is the basis monomial and whose
number of occurrences of each coordinate is its multiplicity in the monomial. -/
theorem exists_bulkWord_mult (mb : BulkIndex[d]) :
    ∃ L : List {a : ℕ // 0 < a},
      ((L.map (natBulkGenerator ℂ d)).prod = BulkBasis[d] mb) ∧
      (∀ k, L.count k = bulkMult d k mb) := by
  classical
  let Le : List (EvenIdx[d]) :=
    (mb.1.support.sort (· ≤ ·)).flatMap (fun a => List.replicate (mb.1 a) a)
  let Lo : List (OddIdx[d]) := mb.2.sort (· ≤ ·)
  let L : List {a : ℕ // 0 < a} := (Le.map Subtype.val) ++ (Lo.map Subtype.val)
  have hprod_even_list : ∀ (l : List (EvenIdx[d])),
      (((l.flatMap (fun a => List.replicate (mb.1 a) a)).map
        (fun a : EvenIdx[d] => (MvPolynomial.X a : MvPolynomial EvenIdx[d] ℂ)))).prod =
        (l.map (fun a => (MvPolynomial.X a) ^ mb.1 a)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
        List.prod_cons]
      rw [show ((List.replicate (mb.1 a) a).map
            (fun x : EvenIdx[d] => (MvPolynomial.X x : MvPolynomial EvenIdx[d] ℂ))).prod =
          (MvPolynomial.X a) ^ mb.1 a by
        rw [List.map_replicate, List.prod_replicate]]
      rw [ih]
  have hprod_even : ((Le.map
        (fun a : EvenIdx[d] => (MvPolynomial.X a : MvPolynomial EvenIdx[d] ℂ))).prod) =
      MvPolynomial.monomial mb.1 (1 : ℂ) := by
    dsimp only [Le]
    rw [hprod_even_list (mb.1.support.sort (· ≤ ·))]
    have hperm : ((mb.1.support.sort (· ≤ ·)).map
          (fun a => (MvPolynomial.X a) ^ mb.1 a)).prod =
        ((mb.1.support.toList).map (fun a => (MvPolynomial.X a) ^ mb.1 a)).prod :=
      List.Perm.prod_eq ((Finset.sort_perm_toList mb.1.support (· ≤ ·)).map
        (fun a : EvenIdx[d] => (MvPolynomial.X a : MvPolynomial EvenIdx[d] ℂ) ^ mb.1 a))
    rw [hperm, Finset.prod_map_toList, MvPolynomial.prod_X_pow_eq_monomial]
  have hgen_even : ∀ a : EvenIdx[d],
      natBulkGenerator ℂ d a.1 = (MvPolynomial.X a) ⊗ₜ[ℂ]
        (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ)) := fun a =>
    natBulkGenerator_of_even ℂ d a.1 a.2
  have hprod_even_tensor :
      (Le.map (fun a : EvenIdx[d] => natBulkGenerator ℂ d a.1)).prod =
        (MvPolynomial.monomial mb.1 (1 : ℂ)) ⊗ₜ[ℂ]
          (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ)) := by
    calc ((Le.map (fun a : EvenIdx[d] => natBulkGenerator ℂ d a.1)).prod)
        = ((Le.map (fun a : EvenIdx[d] => (MvPolynomial.X a) ⊗ₜ[ℂ]
            (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))))).prod := by
          congr 1; exact List.map_congr_left fun a _ => hgen_even a
      _ = (Le.map (fun a => MvPolynomial.X a)).prod ⊗ₜ[ℂ]
            (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ)) := by
          induction Le with
          | nil => simp [Algebra.TensorProduct.one_def]
          | cons a t ih =>
            simp only [List.map_cons, List.prod_cons, ih]
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      _ = _ := by rw [hprod_even]
  have hgen_odd : ∀ a : OddIdx[d],
      natBulkGenerator ℂ d a.1 = (1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
        ExteriorAlgebra.ι ℂ (Finsupp.single a (1 : ℂ)) := by
    intro a
    rw [natBulkGenerator_of_odd ℂ d a.1 a.2]
  have hprod_odd : ((Lo.map (fun a => natBulkGenerator ℂ d a.1))).prod =
      (1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ] OddBasis[d] mb.2 := by
    have hmap : Lo.map (fun a => natBulkGenerator ℂ d a.1) =
        Lo.map (fun a => (1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
          ExteriorAlgebra.ι ℂ (Finsupp.single a (1 : ℂ))) := by
      exact List.map_congr_left fun a _ => hgen_odd a
    rw [hmap]
    calc (Lo.map (fun a => (1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
          ExteriorAlgebra.ι ℂ (Finsupp.single a (1 : ℂ)))).prod
        = (1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
            ((Lo.map (fun a => ExteriorAlgebra.ι ℂ (Finsupp.single a (1 : ℂ)))).prod) := by
          induction Lo with
          | nil => simp [Algebra.TensorProduct.one_def]
          | cons a t ih =>
            simp only [List.map_cons, List.prod_cons, ih]
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      _ = (1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ] OddBasis[d] mb.2 := by
          congr 1
          have h := Module.Basis.exteriorAlgebra_eq_prod_map_sort
            (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) mb.2
          rw [show OddBasis[d] mb.2 = ((mb.2.sort (· ≤ ·) |>.map
              (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d]))).map
                (ExteriorAlgebra.ι ℂ)).prod from h]
          simp only [Lo, List.map_map, Finsupp.basisSingleOne, Finsupp.coe_basisSingleOne]
          rfl
  have hprod_odd_tensor :
      ((Lo.map (fun a : OddIdx[d] => natBulkGenerator ℂ d a.1)).prod) =
        (1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ] OddBasis[d] mb.2 := by
    exact hprod_odd
  have hprod : ((L.map (natBulkGenerator ℂ d)).prod = BulkBasis[d] mb) := by
    have hLmap : L.map (natBulkGenerator ℂ d) =
        (Le.map (fun a : EvenIdx[d] => natBulkGenerator ℂ d a.1)) ++
          (Lo.map (fun a : OddIdx[d] => natBulkGenerator ℂ d a.1)) := by
      simp [L, List.map_map, Function.comp_def]
    rw [hLmap, List.prod_append, hprod_even_tensor, hprod_odd_tensor]
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    change (MvPolynomial.monomial mb.1 (1 : ℂ)) ⊗ₜ[ℂ] OddBasis[d] mb.2 =
      (Module.Basis.tensorProduct (MvPolynomial.basisMonomials EvenIdx[d] ℂ) OddBasis[d]) mb
    rw [Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials]
  have hcount_le : ∀ (k : {a : ℕ // 0 < a}),
      List.count k (Le.map Subtype.val) =
        if hk : Even (d k) then mb.1 ⟨k, hk⟩ else 0 := by
    intro k
    by_cases hk : Even (d k)
    · rw [dif_pos hk]
      let x : EvenIdx[d] := ⟨k, hk⟩
      have hinj : Function.Injective (Subtype.val : EvenIdx[d] → {a : ℕ // 0 < a}) :=
        Subtype.val_injective
      have h1 : List.count (x.val) (Le.map Subtype.val) = List.count x Le :=
        List.count_map_of_injective Le (Subtype.val : EvenIdx[d] → {a : ℕ // 0 < a})
          hinj x
      have hxval : x.val = k := rfl
      rw [hxval] at h1
      rw [h1]
      -- count over Le = flatMap of replicates
      have hflat_count : List.count x Le =
          (List.map (fun a : EvenIdx[d] => if a = x then mb.1 a else 0)
            (mb.1.support.sort (· ≤ ·))).sum := by
        change List.count x ((mb.1.support.sort (· ≤ ·)).flatMap
          (fun a => List.replicate (mb.1 a) a)) = _
        rw [List.count_flatMap]
        apply congrArg List.sum
        apply List.map_congr_left
        intro a _
        change List.count x (List.replicate (mb.1 a) a) =
          if a = x then mb.1 a else 0
        rw [List.count_replicate]
        by_cases ha : a = x
        · subst ha; simp
        · have hval : a.1.1 ≠ x.1.1 := fun h => ha (Subtype.ext (Subtype.ext h))
          simp [ha, hval]
      -- compare sum over sort and sum over support
      let f : EvenIdx[d] → ℕ := fun a => if a = x then mb.1 a else 0
      have hperm : ((mb.1.support.sort (· ≤ ·)).map f).sum =
          ((mb.1.support.toList).map f).sum :=
        List.Perm.sum_eq ((Finset.sort_perm_toList mb.1.support (· ≤ ·)).map f)
      rw [hflat_count, hperm, Finset.sum_map_toList]
      have hsum : (∑ a ∈ mb.1.support, f a) = mb.1 x := by
        by_cases hmem : x ∈ mb.1.support
        · have hsingle : (∑ a ∈ mb.1.support, f a) = f x := by
            apply Finset.sum_eq_single x
            · intro a _ hne
              simp [f, hne]
            · intro h; exact absurd hmem h
          rw [hsingle]
          simp [f]
        · rw [Finsupp.notMem_support_iff.mp hmem]
          apply Finset.sum_eq_zero
          intro a ha
          have hne : a ≠ x := by
            intro h; exact hmem (h ▸ ha)
          simp [f, hne]
      exact hsum
    · rw [dif_neg hk]
      apply List.count_eq_zero_of_not_mem
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨a, _, rfl⟩ := hmem
      exact hk a.2
  have hcount_lo : ∀ (k : {a : ℕ // 0 < a}),
      List.count k (Lo.map Subtype.val) =
        if hko : Odd (d k) then
          (if (⟨k, hko⟩ : OddIdx[d]) ∈ mb.2 then 1 else 0) else 0 := by
    intro k
    by_cases hko : Odd (d k)
    · rw [dif_pos hko]
      let x : OddIdx[d] := ⟨k, hko⟩
      have hinj : Function.Injective (Subtype.val : OddIdx[d] → {a : ℕ // 0 < a}) :=
        Subtype.val_injective
      have h1 : List.count (x.val) (Lo.map Subtype.val) = List.count x Lo :=
        List.count_map_of_injective Lo (Subtype.val : OddIdx[d] → {a : ℕ // 0 < a})
          hinj x
      have hxval : x.val = k := rfl
      rw [hxval] at h1
      rw [h1]
      have hnodup : Lo.Nodup := by
        dsimp [Lo]; exact Finset.sort_nodup mb.2 (· ≤ ·)
      have hmem_iff : x ∈ Lo ↔ x ∈ mb.2 := by
        dsimp [Lo]; simp
      by_cases hmem : x ∈ Lo
      · rw [if_pos (hmem_iff.mp hmem)]
        exact List.count_eq_one_of_mem hnodup hmem
      · rw [if_neg (fun h => hmem (hmem_iff.mpr h))]
        exact List.count_eq_zero_of_not_mem hmem
    · rw [dif_neg hko]
      apply List.count_eq_zero_of_not_mem
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨a, _, rfl⟩ := hmem
      exact hko a.2
  refine ⟨L, hprod, ?_⟩
  intro k
  simp only [L, List.count_append]
  by_cases hk : Even (d k)
  · have hnot : ¬ Odd (d k) := by
      rintro ⟨m, hm⟩; rcases hk with ⟨n, hn⟩; omega
    have hodd0 : List.count k (Lo.map Subtype.val) = 0 := by
      rw [hcount_lo, dif_neg hnot]
    have heven := hcount_le k
    rw [dif_pos hk] at heven
    rw [heven, hodd0, add_zero]
    simp [bulkMult, hk]
  · have heven := hcount_le k
    rw [dif_neg hk] at heven
    rw [heven, zero_add]
    have hodd := hcount_lo k
    by_cases hko : Odd (d k)
    · rw [dif_pos hko] at hodd
      rw [hodd]
      simp [bulkMult, hk, hko]
    · rw [dif_neg hko] at hodd
      rw [hodd]
      simp [bulkMult, hk, hko]

/-- Let `ι` be a homomorphism from cone-and-bulk polynomials to `T`, and let `D k` be left
super-derivatives in the bulk coordinates which vanish on the scalars and curve monomials.
For every bulk monomial `mb`, the coefficient of `b_k (D k y)` at `mb` is its multiplicity
in `mb` times the coefficient of `y`. -/
theorem exists_exponent_coefficient_mul_derivative_eq_mult
    {S : Type} [CommRing S] [Algebra ℂ S]
    {C : Type} [AddCommMonoid C] {T : Type} [Ring T] [Algebra ℂ T]
    (ι : ((S ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ] BulkPoly[d]) →ₐ[ℂ] T) (σ : T → T)
    (D : {a : ℕ // 0 < a} → T →ₗ[ℂ] T) (β : {a : ℕ // 0 < a} → T)
    (hι : ∀ l, ι (1 ⊗ₜ[ℂ] natBulkGenerator ℂ d l) = β l)
    (hmul : ∀ k f g, D k (f * g) = D k f * g + (if Odd (d k) then σ f else f) * D k g)
    (hs : ∀ k (f : S), D k (ι ((f ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1)) = 0)
    (hQ : ∀ k c, D k (ι ((1 ⊗ₜ[ℂ] AddMonoidAlgebra.single c 1) ⊗ₜ[ℂ] 1)) = 0)
    (hβ : ∀ k l, D k (β l) = if k = l then 1 else 0)
    (hσ : ∀ l, σ (β l) = (-1 : ℂ) ^ d l • β l) :
    ∀ (k : {a : ℕ // 0 < a}) (c : C) (mb : BulkIndex[d]) (κ : T →ₗ[ℂ] S),
      (∀ p, κ (ι p) = coneTensorCoefficient (R := ℂ) (S := S) (M := C) d c mb p) →
      ∀ p, κ (β k * D k (ι p)) = (bulkMult d k mb : ℂ) • κ (ι p) := by
  classical
  intro k c mb κ hκ
  obtain ⟨L, hL, hLcount⟩ := exists_bulkWord_mult (d := d) mb
  have hswap_gen : ∀ (k l : {a : ℕ // 0 < a}),
      β k * (if Odd (d k) then σ (β l) else β l) = β l * β k := by
    intro k l
    have hbulk :
        natBulkGenerator ℂ d k *
            (if Odd (d k) then (-1 : ℂ) ^ d l • natBulkGenerator ℂ d l
              else natBulkGenerator ℂ d l) =
          natBulkGenerator ℂ d l * natBulkGenerator ℂ d k := by
      have hk := Nat.even_or_odd (d k)
      have hl := Nat.even_or_odd (d l)
      rcases hk with hk | hk <;> rcases hl with hl | hl
      · rw [ite_eq_right (Nat.not_odd_iff_even.mpr hk),
          natBulkGenerator_of_even ℂ d k hk,
          natBulkGenerator_of_even ℂ d l hl, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_comm (MvPolynomial.X _)]
      · rw [ite_eq_right (Nat.not_odd_iff_even.mpr hk),
          natBulkGenerator_of_even ℂ d k hk,
          natBulkGenerator_of_odd ℂ d l hl, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, one_mul]
      · rw [ite_eq_left hk, natBulkGenerator_of_odd ℂ d k hk,
          natBulkGenerator_of_even ℂ d l hl, Even.neg_one_pow hl, one_smul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul, mul_one, one_mul]
      · rw [ite_eq_left hk, natBulkGenerator_of_odd ℂ d k hk,
          natBulkGenerator_of_odd ℂ d l hl, Odd.neg_one_pow hl,
          ← TensorProduct.tmul_smul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_smul_comm, neg_one_smul]
        exact congrArg _ (neg_eq_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap _ _))
    have h := congrArg (fun y : BulkPoly[d] =>
      ι ((1 : S ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ] y)) hbulk
    have hm : ∀ x y : BulkPoly[d],
        ι ((1 : S ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ] (x * y)) =
          ι (1 ⊗ₜ[ℂ] x) * ι (1 ⊗ₜ[ℂ] y) := by
      intro x y
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    simp only [hm, hι] at h
    by_cases hok : Odd (d k)
    · rw [ite_eq_left hok] at h ⊢
      rw [TensorProduct.tmul_smul, map_smul, hι] at h
      rw [hσ]
      exact h
    · rw [ite_eq_right hok] at h ⊢
      rw [hι] at h
      exact h
  have hone : ∀ k, D k (1 : T) = 0 := fun k =>
    (congrArg (D k) ι.map_one).symm.trans (hs k 1)
  have hword_deriv : ∀ (k : {a : ℕ // 0 < a}) (L' : List {a : ℕ // 0 < a}),
      β k * D k ((L'.map β).prod) =
        ((L'.count k : ℕ) : ℂ) • (L'.map β).prod := by
    intro k L'
    induction L' with
    | nil => simp [hone]
    | cons l L' ih =>
      rw [List.map_cons, List.prod_cons, hmul, hβ, mul_add, ← mul_assoc, ← mul_assoc,
        hswap_gen k l, mul_assoc (β l), ih, mul_smul_comm]
      by_cases hkl : k = l
      · subst hkl
        simp [List.count_cons_self, add_smul, add_comm]
      · simp [hkl, List.count_cons_of_ne (Ne.symm hkl)]
  have hbase : ∀ (f : S) (c' : C) (m : BulkIndex[d]),
      κ (β k * D k (ι ((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' 1) ⊗ₜ[ℂ]
        BulkBasis[d] m))) =
        (bulkMult d k mb : ℂ) •
          κ (ι ((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' 1) ⊗ₜ[ℂ] BulkBasis[d] m)) := by
    intro f c' m
    obtain ⟨Lm, hLm, hLmcount⟩ := exists_bulkWord_mult (d := d) m
    let A : T := (Lm.map β).prod
    let B : T := ι ((f ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1) *
      ι ((1 ⊗ₜ[ℂ] AddMonoidAlgebra.single c' 1) ⊗ₜ[ℂ] 1)
    have hwordm : ι (1 ⊗ₜ[ℂ] BulkBasis[d] m) = A := by
      have h := map_list_prod (ι.comp (Algebra.TensorProduct.includeRight (R := ℂ)
        (A := S ⊗[ℂ] AddMonoidAlgebra ℂ C) (B := BulkPoly[d])))
        (Lm.map (natBulkGenerator ℂ d))
      rw [hLm, List.map_map] at h
      exact h.trans (congrArg List.prod (List.map_congr_left fun l _ => hι l))
    have hfact : ι ((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' 1) ⊗ₜ[ℂ] BulkBasis[d] m) =
        A * B := by
      rw [← hwordm]
      dsimp [B]
      rw [← map_mul, ← map_mul]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    have hw : D k B = 0 := by
      dsimp [B]
      rw [hmul, hs, hQ, zero_mul, mul_zero, add_zero]
    have hN : β k * D k (ι ((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' 1) ⊗ₜ[ℂ]
          BulkBasis[d] m)) =
        (((bulkMult d k m : ℕ) : ℂ) : ℂ) • (A * B) := by
      rw [hfact]
      calc β k * D k (A * B)
          = β k * (D k A * B + (if Odd (d k) then σ A else A) * D k B) := by
              rw [hmul]
        _ = β k * (D k A * B) := by rw [hw, mul_zero, add_zero]
        _ = (β k * D k A) * B := by rw [mul_assoc]
        _ = (((Lm.count k : ℕ) : ℂ) • A) * B := by
              rw [hword_deriv k Lm]
        _ = (((Lm.count k : ℕ) : ℂ) : ℂ) • (A * B) := by
              rw [smul_mul_assoc]
        _ = (((bulkMult d k m : ℕ) : ℂ) : ℂ) • (A * B) := by
              rw [hLmcount k]
    rw [hN, map_smul, ← hfact, hκ, coneTensorCoefficient_tmul,
      Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hm : m = mb
    · subst hm
      simp
    · rw [ite_eq_right hm, zero_smul, smul_zero, smul_zero]
  -- now finish on arbitrary raw polynomial p via basis expansion
  let LinA : ((S ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ] BulkPoly[d]) →ₗ[ℂ] S :=
    κ ∘ₗ LinearMap.mulLeft ℂ (β k) ∘ₗ D k ∘ₗ ι.toLinearMap
  let LinB : ((S ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ] BulkPoly[d]) →ₗ[ℂ] S :=
    (bulkMult d k mb : ℂ) • (κ ∘ₗ ι.toLinearMap)
  have hAB : LinA = LinB := by
    refine TensorProduct.ext (LinearMap.ext fun u => (BulkBasis[d]).ext fun m => ?_)
    show LinA (u ⊗ₜ[ℂ] BulkBasis[d] m) = LinB (u ⊗ₜ[ℂ] BulkBasis[d] m)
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
  intro p
  exact LinearMap.congr_fun hAB p

/-- On a presented Laurent cone-and-bulk completion, multiplication by the coordinate `b_k`
composed with the left super-derivative `∂_k` multiplies the coefficient at a bulk monomial `mb`
by the multiplicity `bulkMult d k mb` of `b_k` in `mb`. -/
theorem coneBulkCoefficient_mul_bulkDerivative_explicit
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (A : AlgCat.{0} ℂ) (τ : TopologicalSpace A) (z a : A) (Q : C → A)
      (b : {k : ℕ // 0 < k} → A)
      (_ : LaurentConeBulkCoordinatesOn degA laur C degC wt d data A τ z a Q b)
      (ops : LaurentConeBulkOperators A C d z a Q b)
      (h : A = coneBulkCompletedAlgebra data),
      ∀ (k : {k : ℕ // 0 < k}) (c : C)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
          Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (x : A),
        coneBulkCoefficient data c mb
            ((eqToIso h).toAlgEquiv (b k * ops.bulkDerivative k x)) =
          (bulkMult d k mb : ℂ) •
            coneBulkCoefficient data c mb ((eqToIso h).toAlgEquiv x) := by
  classical
  let : CommRing laur.1 := laur.2.1
  let : Algebra ℂ laur.1 := laur.2.2.1
  intro A τ z a Q b hc ops h
  obtain ⟨hA, hτ, hz', ha', hQ', hb'⟩ := hc
  subst hA
  have hτ' := eq_of_heq hτ
  have hz'' := eq_of_heq hz'
  have ha'' := eq_of_heq ha'
  have hQ'' := eq_of_heq hQ'
  have hb'' := eq_of_heq hb'
  subst hτ' hz'' ha'' hQ'' hb''
  let bc : {k : ℕ // 0 < k} → degreewiseBulkCoordinateCompletion data.quotData :=
    (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2
  have he : ∀ y, (eqToIso h).toAlgEquiv y = y := fun _ => rfl
  let : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  have hs : ∀ (k : {k : ℕ // 0 < k}) (f : laur.1), ops.bulkDerivative k
      (degreewiseCompletionCanonicalMap data.quotData ((f ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1)) = 0 := by
    intro k f
    rw [← laurentConeBulkScalar_apply degA laur C degC wt d data f]
    exact bulkDerivative_canonicalScalar_eq_zero degA hdegA laur C degC wt d data ops k f
  have hQ : ∀ (k : {k : ℕ // 0 < k}) (c : C), ops.bulkDerivative k
      (degreewiseCompletionCanonicalMap data.quotData
        ((1 ⊗ₜ[ℂ] AddMonoidAlgebra.single c 1) ⊗ₜ[ℂ] 1)) = 0 := by
    intro k c
    rw [← laurentConeBulkGenerators_curve degA laur C degC wt d data c]
    exact ops.bulkDerivative_Q k c
  have hk : ∀ (k : {k : ℕ // 0 < k}) (c : C)
      (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
        Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (x : degreewiseBulkCoordinateCompletion data.quotData),
      coneBulkCoefficient data c mb (bc k * ops.bulkDerivative k x) =
        (bulkMult d k mb : ℂ) • coneBulkCoefficient data c mb x := by
    intro k c mb x
    let : TopologicalSpace laur.1 := ⊥
    have : DiscreteTopology laur.1 := ⟨rfl⟩
    have hcoef : Continuous (coneBulkCoefficient data c mb) := by
      have h := degreewiseCompletionLevelLift_continuous data.quotData _ _
        (coneTensorCoefficient_eq_zero_of_mem data c mb)
      exact (funext fun y => coneBulkCoefficient_eq_levelLift data c mb y) ▸ h
    have hdense : DenseRange (degreewiseCompletionCanonicalMap data.quotData) :=
      (degreewiseCompletionDenseRange data.quotData).2
    -- the value on canonical images via the raw theorem
    have hraw : ∀ p : ((laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ] BulkPoly[d]),
        coneBulkCoefficient data c mb
            (bc k * ops.bulkDerivative k (degreewiseCompletionCanonicalMap data.quotData p)) =
          (bulkMult d k mb : ℂ) •
            coneBulkCoefficient data c mb (degreewiseCompletionCanonicalMap data.quotData p) := by
      intro p
      have h := exists_exponent_coefficient_mul_derivative_eq_mult
        (d := d) (degreewiseCompletionCanonicalMap data.quotData) ops.parity
        ops.bulkDerivative (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2
        (fun l => (laurentConeBulkGenerators_bulk degA laur C degC wt d data l).symm)
        ops.bulkDerivative_mul hs hQ ops.bulkDerivative_b ops.parity_b
        k c mb (coneBulkCoefficient data c mb) (finiteConeBulkCoefficientCanonical data c mb) p
      simpa [bc, finiteConeBulkCoefficientCanonical data c mb] using h
    have hcont1 : Continuous (fun x : degreewiseBulkCoordinateCompletion data.quotData =>
        coneBulkCoefficient data c mb (bc k * ops.bulkDerivative k x)) := by
      have hmulcont : Continuous (fun x : degreewiseBulkCoordinateCompletion data.quotData =>
          bc k * x) :=
        (degreewiseCompletionSeparatelyContinuousMul data.quotData).1 (bc k)
      exact hcoef.comp (hmulcont.comp (ops.bulkDerivative_continuous k))
    have hcont2 : Continuous (fun x : degreewiseBulkCoordinateCompletion data.quotData =>
        (bulkMult d k mb : ℂ) • coneBulkCoefficient data c mb x) := by
      exact continuous_of_discreteTopology.comp hcoef
    exact congrFun (hdense.equalizer hcont1 hcont2 (funext hraw)) x
  intro k c mb x
  rw [he, he]
  exact hk k c mb x

end HodgeAtoms
