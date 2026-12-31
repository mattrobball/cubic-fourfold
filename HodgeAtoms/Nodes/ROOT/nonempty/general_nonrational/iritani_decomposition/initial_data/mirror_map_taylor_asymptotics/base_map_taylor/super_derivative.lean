module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_transfer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.Algebra.TrivSqZeroExt.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_augmentation
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.MvPolynomial.Basic

public section

namespace HodgeAtoms

open scoped TensorProduct

/-- A product of at least two elements of the dual numbers `ℂ ⊕ ℂ` with zero first component is
zero. -/
theorem trivSqZeroExt_prod_eq_zero (l : List (TrivSqZeroExt ℂ ℂ)) (h : ∀ x ∈ l, x.fst = 0)
    (hl : 2 ≤ l.length) : l.prod = 0 := by
  match l, h, hl with
  | x :: y :: l, h, _ =>
    have hx := h x List.mem_cons_self
    have hy := h y (List.mem_cons_of_mem _ List.mem_cons_self)
    have hxy : x * y = 0 := by
      rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x, ← TrivSqZeroExt.inl_fst_add_inr_snd_eq y,
        hx, hy, TrivSqZeroExt.inl_zero, zero_add, zero_add, TrivSqZeroExt.inr_mul_inr]
    rw [List.prod_cons, List.prod_cons, ← mul_assoc, hxy, zero_mul]

/-- Substituting multiples `t_i ε` of `ε` for the variables of a polynomial reads off the
constant coefficient. -/
theorem mvPolynomial_aeval_inr_fst {σ : Type*} (t : σ → ℂ) (p : MvPolynomial σ ℂ) :
    (MvPolynomial.aeval (fun i => (TrivSqZeroExt.inr (t i) : TrivSqZeroExt ℂ ℂ)) p).fst =
      p.coeff 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.coeff_zero_C]
    rfl
  | add p q hp hq => rw [map_add, TrivSqZeroExt.fst_add, hp, hq, MvPolynomial.coeff_add]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, mul_zero]
    classical
    rw [MvPolynomial.coeff_mul_X', Finsupp.support_zero, ite_eq_right (Finset.notMem_empty i)]

/-- Substituting multiples `t_i ε` of `ε` for the variables of a polynomial, where `t` is
supported at one variable, reads off the coefficient of that variable. -/
theorem mvPolynomial_aeval_inr_snd {σ : Type*} (t : σ → ℂ) (j : σ) (ht : ∀ i, i ≠ j → t i = 0)
    (p : MvPolynomial σ ℂ) :
    (MvPolynomial.aeval (fun i => (TrivSqZeroExt.inr (t i) : TrivSqZeroExt ℂ ℂ)) p).snd =
      t j * p.coeff (Finsupp.single j 1) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.coeff_C,
      ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero).symm, mul_zero]
    rfl
  | add p q hp hq =>
    rw [map_add, TrivSqZeroExt.snd_add, hp, hq, MvPolynomial.coeff_add, mul_add]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inr,
      TrivSqZeroExt.fst_inr, MulOpposite.op_zero, zero_smul, add_zero,
      mvPolynomial_aeval_inr_fst, MvPolynomial.coeff_mul_X']
    by_cases hi : i = j
    · subst hi
      rw [ite_eq_left (Finsupp.mem_support_iff.mpr (by
        rw [Finsupp.single_eq_same]; exact one_ne_zero)), tsub_self, smul_eq_mul, mul_comm]
    · rw [ht i hi, smul_zero, ite_eq_right, mul_zero]
      rw [Finsupp.mem_support_iff, not_not]
      exact Finsupp.single_eq_of_ne hi

/-- The algebra map from the exterior algebra to the dual numbers given by a linear functional. -/
theorem exteriorAlgebra_toDual_exists {I : Type*} [LinearOrder I] (t : I → ℂ) :
    ∃ B : ExteriorAlgebra ℂ (I →₀ ℂ) →ₐ[ℂ] TrivSqZeroExt ℂ ℂ,
      (∀ i, B (ExteriorAlgebra.ι ℂ (Finsupp.single i 1)) = TrivSqZeroExt.inr (t i)) ∧
      (∀ ω, (B ω).fst =
        (Finsupp.basisSingleOne (R := ℂ) (ι := I)).ExteriorAlgebra.repr ω ∅) ∧
      ((∀ i, t i = 0) → ∀ ω, (B ω).snd = 0) ∧
      ∀ j, (∀ i, i ≠ j → t i = 0) → ∀ ω, (B ω).snd =
        t j * (Finsupp.basisSingleOne (R := ℂ) (ι := I)).ExteriorAlgebra.repr ω {j} := by
  let b := Finsupp.basisSingleOne (R := ℂ) (ι := I)
  let L : (I →₀ ℂ) →ₗ[ℂ] TrivSqZeroExt ℂ ℂ :=
    TrivSqZeroExt.inrHom ℂ ℂ ∘ₗ Finsupp.linearCombination ℂ t
  let B : ExteriorAlgebra ℂ (I →₀ ℂ) →ₐ[ℂ] TrivSqZeroExt ℂ ℂ :=
    ExteriorAlgebra.lift ℂ ⟨L, fun m => TrivSqZeroExt.inr_mul_inr ℂ _ _⟩
  have hB (m : I →₀ ℂ) : B (ExteriorAlgebra.ι ℂ m) = L m := ExteriorAlgebra.lift_ι_apply ℂ _ _ _
  have hL (i : I) : L (Finsupp.single i 1) = TrivSqZeroExt.inr (t i) := by
    show TrivSqZeroExt.inr (Finsupp.linearCombination ℂ t (Finsupp.single i 1)) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have hL0 (m : I →₀ ℂ) : (L m).fst = 0 := rfl
  have hprod (s : Finset I) : B (b.ExteriorAlgebra s) =
      (List.ofFn fun i : Fin s.card => L (b (s.orderEmbOfFin rfl i))).prod := by
    rw [ExteriorAlgebra.basis_apply_ofCard (b := b) (s := s) rfl,
      ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    exact hB _
  have hfst (ω : ExteriorAlgebra ℂ (I →₀ ℂ)) : (B ω).fst = b.ExteriorAlgebra.repr ω ∅ := by
    rw [exteriorAlgebra_basis_repr_empty]
    have h : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp B = ExteriorAlgebra.algebraMapInv := by
      refine ExteriorAlgebra.hom_ext (LinearMap.ext fun m => ?_)
      refine (congrArg TrivSqZeroExt.fst (hB m)).trans ((hL0 m).trans ?_)
      exact (show ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι ℂ m) = (0 : ℂ) from
        ExteriorAlgebra.lift_ι_apply ℂ _ _ _).symm
    exact AlgHom.congr_fun h ω
  have hsnd (j : I) (ht : ∀ i, i ≠ j → t i = 0) (ω : ExteriorAlgebra ℂ (I →₀ ℂ)) :
      (B ω).snd = t j * b.ExteriorAlgebra.repr ω {j} := by
    have h : (TrivSqZeroExt.sndHom ℂ ℂ) ∘ₗ B.toLinearMap =
        t j • (Finsupp.lapply {j} ∘ₗ b.ExteriorAlgebra.repr.toLinearMap) := by
      refine b.ExteriorAlgebra.ext fun s => ?_
      show (B (b.ExteriorAlgebra s)).snd =
        t j * b.ExteriorAlgebra.repr (b.ExteriorAlgebra s) {j}
      rw [Module.Basis.repr_self]
      by_cases h2 : 2 ≤ s.card
      · rw [hprod, trivSqZeroExt_prod_eq_zero _ (fun x hx => ?_) (by rw [List.length_ofFn]; exact h2),
          Finsupp.single_eq_of_ne, mul_zero, TrivSqZeroExt.snd_zero]
        · rintro rfl
          rw [Finset.card_singleton] at h2
          omega
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
          exact hL0 _
      · rcases Nat.lt_or_ge s.card 1 with h1 | h1
        · obtain rfl := Finset.card_eq_zero.mp (by omega : s.card = 0)
          rw [hprod, Finsupp.single_eq_of_ne (Finset.singleton_ne_empty j), mul_zero]
          exact congrArg TrivSqZeroExt.snd List.prod_nil
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
          have hi : B (b.ExteriorAlgebra {i}) = TrivSqZeroExt.inr (t i) := by
            have hc : (fun x : Fin (Finset.card {i}) =>
                L (b ((Finset.orderEmbOfFin {i} rfl) x))) = fun _ => TrivSqZeroExt.inr (t i) := by
              funext x
              rw [Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {i} rfl x), ← hL i]
              exact congrArg L (congrFun Finsupp.coe_basisSingleOne i)
            rw [hprod, hc, List.ofFn_const, Finset.card_singleton, List.replicate_one,
              List.prod_singleton]
          rw [hi, TrivSqZeroExt.snd_inr]
          by_cases hij : i = j
          · rw [hij, Finsupp.single_eq_same, mul_one]
          · rw [ht i hij, Finsupp.single_eq_of_ne, mul_zero]
            exact fun h => hij (Finset.singleton_injective h).symm
    exact LinearMap.congr_fun h ω
  refine ⟨B, fun i => (hB _).trans (hL i), hfst, fun ht ω => ?_, hsnd⟩
  have h : B = (Algebra.ofId ℂ _).comp ExteriorAlgebra.algebraMapInv := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun m => ?_)
    refine (hB m).trans ?_
    have h1 : L m = 0 := by
      show TrivSqZeroExt.inr (Finsupp.linearCombination ℂ t m) = 0
      rw [show t = 0 from funext ht, Finsupp.linearCombination_zero, LinearMap.zero_apply,
        TrivSqZeroExt.inr_zero]
    refine h1.trans (Eq.symm ?_)
    exact (congrArg (Algebra.ofId ℂ (TrivSqZeroExt ℂ ℂ))
      (show ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι ℂ m) = (0 : ℂ) from
        ExteriorAlgebra.lift_ι_apply ℂ _ _ _)).trans (map_zero _)
  rw [h]
  rfl

/-- For every generator `x_β` of the superpolynomial algebra there is an algebra map to the dual
numbers with `x_β ↦ ε` and all other generators sent to zero, whose `ε`-component is the
coefficient at the monomial `x_β`. -/
theorem bulkBasis_linear_exists {ι : Type*} (w : ι → ℤ) [LinearOrder {α : ι // Odd (w α)}]
    [DecidableEq ι] (β : ι) :
    ∃ (ν : ({α : ι // Even (w α)} →₀ ℕ) × Finset {α : ι // Odd (w α)})
      (ε : BulkSuperPolynomialAlgebra ℂ w →ₐ[ℂ] TrivSqZeroExt ℂ ℂ),
      (∀ x, ((MvPolynomial.basisMonomials {α : ι // Even (w α)} ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := {α : ι // Odd (w α)})).ExteriorAlgebra).repr x ν =
          (ε x).snd) ∧
      ∀ j, ε (bulkGenerator ℂ w j) = TrivSqZeroExt.inr (if j = β then 1 else 0) := by
  obtain ⟨B, hBι, hB1, hB0, hB2⟩ := exteriorAlgebra_toDual_exists
    fun α : {α : ι // Odd (w α)} => if α.val = β then (1 : ℂ) else 0
  let g : {α : ι // Even (w α)} → ℂ := fun α => if α.val = β then 1 else 0
  let A := MvPolynomial.aeval (R := ℂ) (fun i => (TrivSqZeroExt.inr (g i) : TrivSqZeroExt ℂ ℂ))
  let ε : BulkSuperPolynomialAlgebra ℂ w →ₐ[ℂ] TrivSqZeroExt ℂ ℂ :=
    Algebra.TensorProduct.lift A B fun _ _ => Commute.all _ _
  have hε (p : MvPolynomial {α : ι // Even (w α)} ℂ)
      (ω : ExteriorAlgebra ℂ ({α : ι // Odd (w α)} →₀ ℂ)) :
      (ε (p ⊗ₜ ω)).snd = (A p).fst * (B ω).snd + (B ω).fst * (A p).snd := by
    refine (congrArg TrivSqZeroExt.snd (Algebra.TensorProduct.lift_tmul _ _ _ p ω)).trans ?_
    rw [TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul, mul_comm (A p).snd]
  have hgen (j : ι) : ε (bulkGenerator ℂ w j) =
      TrivSqZeroExt.inr (if j = β then 1 else 0) := by
    rw [bulkGenerator]
    split_ifs with h hj hj
    · refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
      rw [MvPolynomial.aeval_X, map_one, mul_one]
      exact congrArg _ (ite_eq_left hj)
    · refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
      rw [MvPolynomial.aeval_X, map_one, mul_one]
      exact congrArg _ (ite_eq_right hj)
    · refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
      rw [map_one, one_mul]
      exact (hBι _).trans (congrArg _ (ite_eq_left hj))
    · refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
      rw [map_one, one_mul]
      exact (hBι _).trans (congrArg _ (ite_eq_right hj))
  have hfin (ν : ({α : ι // Even (w α)} →₀ ℕ) × Finset {α : ι // Odd (w α)})
      (h : ∀ p ω, p.coeff ν.1 * (Finsupp.basisSingleOne (R := ℂ)
        (ι := {α : ι // Odd (w α)})).ExteriorAlgebra.repr ω ν.2 =
          (A p).fst * (B ω).snd + (B ω).fst * (A p).snd) (x) :
      ((MvPolynomial.basisMonomials {α : ι // Even (w α)} ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := {α : ι // Odd (w α)})).ExteriorAlgebra).repr x ν =
          (ε x).snd := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, Finsupp.zero_apply, TrivSqZeroExt.snd_zero]
    | tmul p ω =>
      refine Eq.trans ?_ ((h p ω).trans (hε p ω).symm)
      obtain ⟨n, s⟩ := ν
      rw [Module.Basis.tensorProduct_repr_tmul_apply, MvPolynomial.basisMonomials_repr_apply,
        smul_eq_mul, mul_comm]
    | add x y hx hy =>
      rw [map_add, map_add, Finsupp.add_apply, hx, hy, TrivSqZeroExt.snd_add]
  by_cases hβ : Even (w β)
  · refine ⟨(Finsupp.single ⟨β, hβ⟩ 1, ∅), ε, hfin _ fun p ω => ?_, hgen⟩
    rw [hB0 (fun i => ite_eq_right fun (hi : i.val = β) => (Int.not_even_iff_odd.mpr i.2) (hi ▸ hβ)) ω, hB1,
      mvPolynomial_aeval_inr_snd g ⟨β, hβ⟩
        (fun i hi => ite_eq_right fun h => hi (Subtype.ext h)) p]
    rw [show g ⟨β, hβ⟩ = 1 from ite_eq_left rfl]
    ring
  · have hβ' : Odd (w β) := Int.not_even_iff_odd.mp hβ
    refine ⟨(0, {⟨β, hβ'⟩}), ε, hfin _ fun p ω => ?_, hgen⟩
    have hg : g = 0 := funext fun i => ite_eq_right fun (hi : i.val = β) => hβ (hi ▸ i.2)
    have hA : (A p).snd = 0 := by
      show (MvPolynomial.aeval (fun i => (TrivSqZeroExt.inr (g i) : TrivSqZeroExt ℂ ℂ)) p).snd = 0
      rcases isEmpty_or_nonempty {α : ι // Even (w α)} with h | ⟨⟨j⟩⟩
      · obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective _ p
        rw [MvPolynomial.aeval_C]
        rfl
      · rw [mvPolynomial_aeval_inr_snd g j (fun i _ => by rw [hg]; rfl), hg]
        exact zero_mul _
    rw [hA, mul_zero, add_zero, hB2 ⟨β, hβ'⟩ (fun i hi => ite_eq_right fun h => hi (Subtype.ext h)),
      mvPolynomial_aeval_inr_fst, ite_eq_left rfl, one_mul]

/-- **Substitution without constant term, to first order.** For every generator `x_β` there is
a monomial (the monomial `x_β`) such that, when linear combinations of the generators are
substituted for the variables of a series, the coefficient at it is the corresponding
combination of the linear coefficients of the series. -/
theorem bulkSubstitution_linear {ι : Type*} [Finite ι] (w : ι → ℤ)
    [LinearOrder {α : ι // Odd (w α)}] (β : ι) :
    ∃ ν : ({α : ι // Even (w α)} →₀ ℕ) × Finset {α : ι // Odd (w α)},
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
  obtain ⟨ν, ε, hε, hg⟩ := bulkBasis_linear_exists w β
  refine ⟨ν, fun {J V} _ _ _ c f => ?_, fun {V} _ _ κ => ?_⟩
  · have hs (a : J) : ε (∑ᶠ α : ι, c a α • bulkGenerator ℂ w α) = TrivSqZeroExt.inr (c a β) := by
      haveI := Fintype.ofFinite ι
      rw [finsum_eq_sum_of_fintype, map_sum, Finset.sum_eq_single β (fun α _ hα => ?_)
        (fun h => absurd (Finset.mem_univ _) h), map_smul, hg, ite_eq_left rfl,
        ← TrivSqZeroExt.inr_smul, smul_eq_mul, mul_one]
      rw [map_smul, hg, ite_eq_right hα, TrivSqZeroExt.inr_zero, smul_zero]
    have hm (m : J →₀ ℕ) : ε (((m.toMultiset.sort (· ≤ ·)).map fun a =>
        ∑ᶠ α : ι, c a α • bulkGenerator ℂ w α).prod) =
        ((m.toMultiset.sort (· ≤ ·)).map fun a =>
          (TrivSqZeroExt.inr (c a β) : TrivSqZeroExt ℂ ℂ)).prod := by
      rw [map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun a _ => hs a)
    rw [← finsum_mem_range (f := fun m : J →₀ ℕ => ((MvPolynomial.basisMonomials
        {α : ι // Even (w α)} ℂ).tensorProduct (Finsupp.basisSingleOne (R := ℂ)
          (ι := {α : ι // Odd (w α)})).ExteriorAlgebra).repr
            (((m.toMultiset.sort (· ≤ ·)).map fun a =>
              ∑ᶠ α : ι, c a α • bulkGenerator ℂ w α).prod) ν • f m)
        (Finsupp.single_left_injective (one_ne_zero (α := ℕ))) |>.trans
        (finsum_congr fun a => ?_)]
    · refine finsum_congr fun m => ?_
      by_cases hr : m ∈ Set.range fun a : J => Finsupp.single a 1
      · exact (finsum_eq_if.trans (ite_eq_left hr)).symm
      · refine Eq.trans ?_ (finsum_eq_if.trans (ite_eq_right hr)).symm
        rw [hε, hm]
        have h0 : (((m.toMultiset.sort (· ≤ ·)).map fun a =>
            (TrivSqZeroExt.inr (c a β) : TrivSqZeroExt ℂ ℂ)).prod).snd = 0 := by
          by_cases h2 : 2 ≤ (m.toMultiset.sort (· ≤ ·)).length
          · rw [trivSqZeroExt_prod_eq_zero _ (fun x hx => ?_) (by rw [List.length_map]; exact h2),
              TrivSqZeroExt.snd_zero]
            obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
            exact TrivSqZeroExt.fst_inr _ _
          · rw [Multiset.length_sort] at h2
            rcases Nat.lt_or_ge m.toMultiset.card 1 with h1 | h1
            · rw [Multiset.card_eq_zero.mp (by omega : m.toMultiset.card = 0),
                Multiset.sort_zero, List.map_nil, List.prod_nil, TrivSqZeroExt.snd_one]
            · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp (by omega : m.toMultiset.card = 1)
              refine absurd ⟨a, ?_⟩ hr
              rw [← Finsupp.toMultiset_toFinsupp m, ha, Multiset.toFinsupp_singleton]
        rw [h0, zero_smul]
    · rw [hε, hm, Finsupp.toMultiset_single, one_smul, Multiset.sort_singleton, List.map_singleton,
        List.prod_singleton, TrivSqZeroExt.snd_inr]
  · rw [finsum_eq_single _ β fun a ha => ?_]
    · rw [hε, hg, ite_eq_left rfl, TrivSqZeroExt.snd_inr, one_smul]
    · rw [hε, hg, ite_eq_right ha, TrivSqZeroExt.snd_inr, zero_smul]

end HodgeAtoms
