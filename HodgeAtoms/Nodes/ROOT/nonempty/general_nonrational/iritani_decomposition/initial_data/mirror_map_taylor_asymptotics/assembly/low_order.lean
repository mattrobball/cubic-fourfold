module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_transfer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_derivative
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Order.Antidiag.Finsupp
import TauCeti.RingTheory.MvPolynomial.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

public section

namespace HodgeAtoms

open scoped TensorProduct

/-- Doubling all generators is an algebra endomorphism of the superpolynomial algebra which
multiplies the coefficient at a monomial with `n` factors by `2 ^ n`. -/
theorem bulkDoubling_exists {ι : Type*} (w : ι → ℤ) [LinearOrder {α : ι // Odd (w α)}] :
    ∃ σ : BulkSuperPolynomialAlgebra ℂ w →ₐ[ℂ] BulkSuperPolynomialAlgebra ℂ w,
      (∀ j, σ (bulkGenerator ℂ w j) = (2 : ℂ) • bulkGenerator ℂ w j) ∧
      ∀ x (ν : ({α : ι // Even (w α)} →₀ ℕ) × Finset {α : ι // Odd (w α)}),
        ((MvPolynomial.basisMonomials {α : ι // Even (w α)} ℂ).tensorProduct
          (Finsupp.basisSingleOne (R := ℂ) (ι := {α : ι // Odd (w α)})).ExteriorAlgebra).repr
            (σ x) ν =
          (2 : ℂ) ^ (ν.1.sum (fun _ n => n) + ν.2.card) *
            ((MvPolynomial.basisMonomials {α : ι // Even (w α)} ℂ).tensorProduct
              (Finsupp.basisSingleOne (R := ℂ) (ι := {α : ι // Odd (w α)})).ExteriorAlgebra).repr
                x ν := by
  classical
  let b := (MvPolynomial.basisMonomials {α : ι // Even (w α)} ℂ).tensorProduct
    (Finsupp.basisSingleOne (R := ℂ) (ι := {α : ι // Odd (w α)})).ExteriorAlgebra
  let A : MvPolynomial {α : ι // Even (w α)} ℂ →ₐ[ℂ] MvPolynomial {α : ι // Even (w α)} ℂ :=
    MvPolynomial.aeval fun i => (2 : ℂ) • MvPolynomial.X i
  let L : ({α : ι // Odd (w α)} →₀ ℂ) →ₗ[ℂ] ({α : ι // Odd (w α)} →₀ ℂ) := (2 : ℂ) • LinearMap.id
  let E := ExteriorAlgebra.map L
  let σ : BulkSuperPolynomialAlgebra ℂ w →ₐ[ℂ] BulkSuperPolynomialAlgebra ℂ w :=
    Algebra.TensorProduct.map A E
  have hA (e : {α : ι // Even (w α)} →₀ ℕ) : A (MvPolynomial.monomial e 1) =
      (2 : ℂ) ^ (e.sum fun _ n => n) • MvPolynomial.monomial e 1 := by
    refine (MvPolynomial.aeval_monomial _ _ _).trans ?_
    rw [map_one, one_mul, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul]
    show ∏ i ∈ e.support, ((2 : ℂ) • MvPolynomial.X i) ^ e i = _
    rw [Finset.prod_congr rfl fun i _ => smul_pow (2 : ℂ) (MvPolynomial.X i) (e i),
      Finset.prod_smul, Finset.prod_pow_eq_pow_sum]
    rfl
  have hE (s : Finset {α : ι // Odd (w α)}) :
      E ((Finsupp.basisSingleOne (R := ℂ)).ExteriorAlgebra s) =
        (2 : ℂ) ^ s.card • (Finsupp.basisSingleOne (R := ℂ)).ExteriorAlgebra s := by
    rw [ExteriorAlgebra.basis_apply_ofCard
      (b := Finsupp.basisSingleOne (R := ℂ) (ι := {α : ι // Odd (w α)})) (s := s) rfl,
      ExteriorAlgebra.ιMulti_family]
    refine (ExteriorAlgebra.map_apply_ιMulti _ _).trans ?_
    refine ((ExteriorAlgebra.ιMulti ℂ s.card).toMultilinearMap.map_smul_univ
      (fun _ => (2 : ℂ)) _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  refine ⟨σ, fun j => ?_, fun x ν => ?_⟩
  · rw [bulkGenerator]
    split_ifs with h
    · refine (Algebra.TensorProduct.map_tmul _ _ _ _).trans ?_
      rw [map_one, MvPolynomial.aeval_X, TensorProduct.smul_tmul']
    · refine (Algebra.TensorProduct.map_tmul _ _ _ _).trans ?_
      rw [map_one, ExteriorAlgebra.map_apply_ι, ← TensorProduct.tmul_smul]
      exact congrArg _ (map_smul (ExteriorAlgebra.ι ℂ) (2 : ℂ) _)
  · have h : (Finsupp.lapply ν ∘ₗ b.repr.toLinearMap) ∘ₗ σ.toLinearMap =
        (2 : ℂ) ^ (ν.1.sum (fun _ n => n) + ν.2.card) •
          (Finsupp.lapply ν ∘ₗ b.repr.toLinearMap) := by
      refine b.ext fun μ => ?_
      have hσ : σ (b μ) = (2 : ℂ) ^ (μ.1.sum (fun _ n => n) + μ.2.card) • b μ := by
        obtain ⟨e, s⟩ := μ
        have hb : b (e, s) = MvPolynomial.monomial e 1 ⊗ₜ
            (Finsupp.basisSingleOne (R := ℂ)).ExteriorAlgebra s := by
          refine (Module.Basis.tensorProduct_apply _ _ _ _).trans ?_
          rw [MvPolynomial.coe_basisMonomials]
        rw [hb]
        refine (Algebra.TensorProduct.map_tmul _ _ _ _).trans ?_
        rw [hA, hE, TensorProduct.smul_tmul_smul, pow_add]
      show b.repr (σ (b μ)) ν = (2 : ℂ) ^ _ * b.repr (b μ) ν
      rw [hσ, map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self]
      by_cases hμ : ν = μ
      · rw [hμ]
      · rw [Finsupp.single_eq_of_ne hμ, mul_zero, mul_zero]
    exact LinearMap.congr_fun h x

/-- The product of `n` linear combinations of generators of the superpolynomial algebra has
nonzero coefficients only at monomials with `n` factors. -/
theorem bulkProduct_length_of_coeff_ne_zero {ι J : Type*} (w : ι → ℤ)
    [LinearOrder {α : ι // Odd (w α)}] (c : J → ι → ℂ) (l : List J)
    (ν : ({α : ι // Even (w α)} →₀ ℕ) × Finset {α : ι // Odd (w α)})
    (h : ((MvPolynomial.basisMonomials {α : ι // Even (w α)} ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := {α : ι // Odd (w α)})).ExteriorAlgebra).repr
          ((l.map fun a => ∑ᶠ α : ι, c a α • bulkGenerator ℂ w α).prod) ν ≠ 0) :
    l.length = ν.1.sum (fun _ n => n) + ν.2.card := by
  obtain ⟨σ, hσ, hr⟩ := bulkDoubling_exists w
  have hy (a : J) : σ (∑ᶠ α : ι, c a α • bulkGenerator ℂ w α) =
      (2 : ℂ) • ∑ᶠ α : ι, c a α • bulkGenerator ℂ w α :=
    finsum_induction (fun x => σ x = (2 : ℂ) • x) (by rw [map_zero, smul_zero])
      (fun x y hx hy => by rw [map_add, hx, hy, smul_add])
      fun α => by rw [map_smul, hσ, smul_comm]
  have hp : σ ((l.map fun a => ∑ᶠ α : ι, c a α • bulkGenerator ℂ w α).prod) =
      (2 : ℂ) ^ l.length • (l.map fun a => ∑ᶠ α : ι, c a α • bulkGenerator ℂ w α).prod := by
    clear h
    induction l with
    | nil => rw [List.map_nil, List.prod_nil, map_one, List.length_nil, pow_zero, one_smul]
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, hy, smul_mul_smul_comm, List.length_cons,
        pow_succ']
  have h1 := hr ((l.map fun a => ∑ᶠ α : ι, c a α • bulkGenerator ℂ w α).prod) ν
  rw [hp, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  have h2 : ((2 ^ l.length : ℕ) : ℂ) = ((2 ^ (ν.1.sum (fun _ n => n) + ν.2.card) : ℕ) : ℂ) := by
    push_cast
    exact mul_right_cancel₀ h h1
  exact Nat.pow_right_injective le_rfl (Nat.cast_injective h2)

/-- After the substitution of finitely many nonzero linear combinations of the generators, only
finitely many monomials in the old variables contribute to a given monomial. -/
theorem bulkSubstitution_support_finite {ι J : Type*} (w : ι → ℤ)
    [LinearOrder {α : ι // Odd (w α)}] [LinearOrder J] (c : J → ι → ℂ)
    (hc : {a : J | ∃ α, c a α ≠ 0}.Finite)
    (ν : ({α : ι // Even (w α)} →₀ ℕ) × Finset {α : ι // Odd (w α)}) :
    (Function.support fun m : J →₀ ℕ =>
      ((MvPolynomial.basisMonomials {α : ι // Even (w α)} ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := {α : ι // Odd (w α)})).ExteriorAlgebra).repr
          (((m.toMultiset.sort (· ≤ ·)).map fun a =>
            ∑ᶠ α : ι, c a α • bulkGenerator ℂ w α).prod) ν).Finite := by
  refine (Finset.finite_toSet (hc.toFinset.finsuppAntidiag
    (ν.1.sum (fun _ n => n) + ν.2.card))).subset fun m hm => ?_
  have hs : m.support ⊆ hc.toFinset := by
    intro a ha
    rw [Set.Finite.mem_toFinset]
    by_contra h0
    refine hm ?_
    show ((MvPolynomial.basisMonomials {α : ι // Even (w α)} ℂ).tensorProduct
      (Finsupp.basisSingleOne (R := ℂ) (ι := {α : ι // Odd (w α)})).ExteriorAlgebra).repr _ ν = 0
    rw [List.prod_eq_zero, map_zero, Finsupp.zero_apply]
    refine List.mem_map.mpr ⟨a, ?_, ?_⟩
    · rw [Multiset.mem_sort, Finsupp.mem_toMultiset]
      exact ha
    · refine (finsum_congr fun α => ?_).trans finsum_zero
      rw [show c a α = 0 from by_contra fun h => h0 ⟨α, h⟩, zero_smul]
  have hl := bulkProduct_length_of_coeff_ne_zero w c _ ν hm
  rw [Multiset.length_sort, Finsupp.card_toMultiset] at hl
  refine Finset.mem_coe.mpr (Finset.mem_finsuppAntidiag.mpr ⟨?_, hs⟩)
  rw [← hl]
  exact (Finsupp.sum_of_support_subset m hs (fun _ => id) fun _ _ => rfl).symm

/-- **Substitution without constant term, to first order, at a given monomial.** A monomial with
one factor is a generator `x_β`; the coefficient at it of a substitution of linear combinations
of the generators is the corresponding combination of linear coefficients. -/
theorem bulkSubstitution_of_order_one {ι : Type*} [Finite ι] (w : ι → ℤ)
    [LinearOrder {α : ι // Odd (w α)}]
    (ν : ({α : ι // Even (w α)} →₀ ℕ) × Finset {α : ι // Odd (w α)})
    (hν : ν.1.sum (fun _ n => n) + ν.2.card = 1) :
    ∃ β : ι,
      (∀ {J V : Type*} [LinearOrder J] [AddCommGroup V] [Module ℂ V] (c : J → ι → ℂ)
        (f : (J →₀ ℕ) → V),
        ∑ᶠ m : J →₀ ℕ, ((MvPolynomial.basisMonomials {α : ι // Even (w α)} ℂ).tensorProduct
          (Finsupp.basisSingleOne (R := ℂ) (ι := {α : ι // Odd (w α)})).ExteriorAlgebra).repr
            (((m.toMultiset.sort (· ≤ ·)).map fun a =>
              ∑ᶠ α : ι, c a α • bulkGenerator ℂ w α).prod) ν • f m =
          ∑ᶠ a : J, c a β • f (Finsupp.single a 1)) ∧
      ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] (κ : ι → V),
        ∑ᶠ a : ι, ((MvPolynomial.basisMonomials {α : ι // Even (w α)} ℂ).tensorProduct
          (Finsupp.basisSingleOne (R := ℂ) (ι := {α : ι // Odd (w α)})).ExteriorAlgebra).repr
            (bulkGenerator ℂ w a) ν • κ a = κ β := by
  classical
  let b := (MvPolynomial.basisMonomials {α : ι // Even (w α)} ℂ).tensorProduct
    (Finsupp.basisSingleOne (R := ℂ) (ι := {α : ι // Odd (w α)})).ExteriorAlgebra
  obtain ⟨β, hβ⟩ : ∃ β : ι, b ν = bulkGenerator ℂ w β := by
    obtain ⟨e, s⟩ := ν
    have hb : b (e, s) = MvPolynomial.monomial e 1 ⊗ₜ
        (Finsupp.basisSingleOne (R := ℂ)).ExteriorAlgebra s := by
      refine (Module.Basis.tensorProduct_apply _ _ _ _).trans ?_
      rw [MvPolynomial.coe_basisMonomials]
    rw [hb]
    have hν' : e.sum (fun _ n => n) + s.card = 1 := hν
    rcases Nat.eq_zero_or_pos s.card with h0 | h0
    · obtain ⟨β, rfl⟩ := (Finsupp.sum_eq_one_iff e).mp (by omega)
      obtain rfl := Finset.card_eq_zero.mp h0
      refine ⟨β.val, ?_⟩
      rw [bulkGenerator, dif_pos β.2]
      refine congrArg₂ _ rfl ?_
      rw [ExteriorAlgebra.basis_apply_ofCard
        (b := Finsupp.basisSingleOne (R := ℂ) (ι := {α : ι // Odd (w α)})) (s := ∅) rfl,
        ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply]
      exact List.prod_nil
    · obtain ⟨β, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
      have he : e = 0 := (Finsupp.degree_eq_zero_iff e).mp
        (by have : e.degree = e.sum (fun _ n => n) := rfl
            omega)
      subst he
      refine ⟨β.val, ?_⟩
      rw [bulkGenerator, dif_neg (Int.not_even_iff_odd.mpr β.2),
        TauCeti.ExteriorAlgebra.basis_singleton, Finsupp.coe_basisSingleOne]
      rfl
  obtain ⟨ν', h1, h2⟩ := bulkSubstitution_linear w β
  have h3 : b.repr (bulkGenerator ℂ w β) ν' = 1 := by
    have h4 := congrArg ULift.down (h2 (V := ULift ℂ) fun a => ULift.up (if a = β then 1 else 0))
    rw [finsum_eq_single _ β fun a ha => by
      rw [ite_eq_right ha]; exact smul_zero _, ite_eq_left rfl] at h4
    exact (mul_one _).symm.trans h4
  rw [← hβ, Module.Basis.repr_self] at h3
  obtain rfl : ν' = ν := by
    by_contra hne
    rw [Finsupp.single_eq_of_ne hne] at h3
    exact zero_ne_one h3
  exact ⟨β, h1, h2⟩

/-- Let `f_k` be linear functionals on a vector space such that every vector is killed by all but
finitely many of them. The same holds for the maps they induce on a tensor product. -/
theorem tensorFunctional_support_finite {V R : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup R] [Module ℂ R] (f : ℕ → R →ₗ[ℂ] ℂ)
    (hf : ∀ s, {k : ℕ | f k s ≠ 0}.Finite) (t : V ⊗[ℂ] R) :
    {k : ℕ | ((TensorProduct.rid ℂ V).toLinearMap.comp (LinearMap.lTensor V (f k))) t ≠ 0}.Finite := by
  induction t using TensorProduct.induction_on with
  | zero =>
    refine Set.finite_empty.subset fun k hk => hk (map_zero _)
  | tmul v s =>
    refine (hf s).subset fun k hk h => hk ?_
    refine (TensorProduct.rid_tmul _ _).trans ?_
    rw [h, zero_smul]
  | add x y hx hy =>
    refine (hx.union hy).subset fun k hk => ?_
    by_contra h
    rw [Set.mem_union, not_or] at h
    exact hk ((map_add _ x y).trans (by rw [not_not.mp h.1, not_not.mp h.2, add_zero]))

end HodgeAtoms
