module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.multiplicative_sequence_whitney
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_todd_operation_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_todd_operation_series_rank_one
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.PowerSeries.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_todd_operation_series.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.chern_operation_total_zero
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.rank_one
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_twisting
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_operation_rank_bound
import TauCeti.RingTheory.PowerSeries.CharacteristicSeries
import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
import TauCeti.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Symmetric.Sum
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Algebra.DirectSum.Module

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators IsMulCommutative

namespace HodgeAtoms.Stack

universe u

/-- An algebra homomorphism commutes with multivariate polynomial evaluation. -/
theorem algHom_aeval {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    [Algebra R S] [Algebra R T] {σ : Type*} (φ : S →ₐ[R] T) (g : σ → S)
    (p : MvPolynomial σ R) :
    φ (MvPolynomial.aeval g p) = MvPolynomial.aeval (fun i => φ (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, AlgHom.commutes φ r]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => simp only [map_mul, MvPolynomial.aeval_X, hp]

/-- Pure polynomial Whitney identity in `MvPolynomial (Fin n₁ ⊕ Fin n₂) R` for any
multiplicative sequence: the `(i+1)`-st elementary symmetric polynomial of the joined alphabet is
substituted by its antidiagonal convolution in the two blocks, and the degree-`k` value equals the
antidiagonal convolution of the two block polynomials. -/
theorem multiplicativeSequence_whitney_poly {R : Type u} [CommRing R]
    (Q : PowerSeries R) (n₁ n₂ k : ℕ) :
    let eLeft : ℕ → MvPolynomial (Fin n₁ ⊕ Fin n₂) R := fun a =>
      if ha0 : a = 0 then 1 else if h : a ≤ n₁ then MvPolynomial.X (Sum.inl ⟨a - 1, by omega⟩) else 0
    let eRight : ℕ → MvPolynomial (Fin n₁ ⊕ Fin n₂) R := fun b =>
      if hb0 : b = 0 then 1 else if h : b ≤ n₂ then MvPolynomial.X (Sum.inr ⟨b - 1, by omega⟩) else 0
    MvPolynomial.aeval (fun i : Fin (n₁ + n₂) =>
        ∑ p ∈ Finset.antidiagonal (i.val + 1), eLeft p.1 * eRight p.2)
      (Q.multiplicativeSequence (n₁ + n₂) k) =
      ∑ p ∈ Finset.antidiagonal k,
        MvPolynomial.rename Sum.inl (Q.multiplicativeSequence n₁ p.1) *
        MvPolynomial.rename Sum.inr (Q.multiplicativeSequence n₂ p.2) := by
  classical
  dsimp only
  let eLeft : ℕ → MvPolynomial (Fin n₁ ⊕ Fin n₂) R := fun a =>
    if ha0 : a = 0 then 1 else if h : a ≤ n₁ then MvPolynomial.X (Sum.inl ⟨a - 1, by omega⟩) else 0
  let eRight : ℕ → MvPolynomial (Fin n₁ ⊕ Fin n₂) R := fun b =>
    if hb0 : b = 0 then 1 else if h : b ≤ n₂ then MvPolynomial.X (Sum.inr ⟨b - 1, by omega⟩) else 0
  change MvPolynomial.aeval (fun i : Fin (n₁ + n₂) =>
      ∑ p ∈ Finset.antidiagonal (i.val + 1), eLeft p.1 * eRight p.2)
      (Q.multiplicativeSequence (n₁ + n₂) k) =
    ∑ p ∈ Finset.antidiagonal k,
      MvPolynomial.rename Sum.inl (Q.multiplicativeSequence n₁ p.1) *
      MvPolynomial.rename Sum.inr (Q.multiplicativeSequence n₂ p.2)
  let φvars : Fin n₁ ⊕ Fin n₂ → MvPolynomial (Fin n₁ ⊕ Fin n₂) R :=
    Sum.elim
      (fun i : Fin n₁ => MvPolynomial.rename Sum.inl
        (MvPolynomial.esymm (Fin n₁) R (i.val + 1)))
      (fun j : Fin n₂ => MvPolynomial.rename Sum.inr
        (MvPolynomial.esymm (Fin n₂) R (j.val + 1)))
  let Φ : MvPolynomial (Fin n₁ ⊕ Fin n₂) R →ₐ[R] MvPolynomial (Fin n₁ ⊕ Fin n₂) R :=
    MvPolynomial.aeval φvars
  have hΦinj : Function.Injective Φ := by
    have hind : AlgebraicIndependent R (Sum.elim
        (fun i : Fin n₁ => MvPolynomial.rename Sum.inl
          (MvPolynomial.esymm (Fin n₁) R (i.val + 1)))
        (fun j : Fin n₂ => MvPolynomial.rename Sum.inr
          (MvPolynomial.esymm (Fin n₂) R (j.val + 1)))) :=
      TauCeti.algebraicIndependent_esymm_sum_type (σ := Fin n₁) (τ := Fin n₂)
        (m := n₁) (n := n₂) R (by simp) (by simp)
    exact algebraicIndependent_iff_injective_aeval.mp hind
  refine hΦinj ?_
  have hLeftImage : ∀ a : ℕ, Φ (eLeft a) =
      MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin n₁) R a) := by
    intro a
    by_cases ha0 : a = 0
    · subst ha0
      simp [eLeft, Φ, φvars]
    · by_cases ha : a ≤ n₁
      · have hval : eLeft a = MvPolynomial.X (Sum.inl ⟨a - 1, by omega⟩) := by
          simp [eLeft, ha0, ha]
        rw [hval]
        change MvPolynomial.aeval φvars (MvPolynomial.X (Sum.inl ⟨a - 1, by omega⟩)) = _
        rw [MvPolynomial.aeval_X]
        change MvPolynomial.rename Sum.inl
          (MvPolynomial.esymm (Fin n₁) R ((⟨a - 1, by omega⟩ : Fin n₁).val + 1)) = _
        congr 1
        have hsub : (⟨a - 1, by omega⟩ : Fin n₁).val + 1 = a := by simp; omega
        rw [hsub]
      · have hval : eLeft a = 0 := by simp [eLeft, ha0, ha]
        have hzero : MvPolynomial.esymm (Fin n₁) R a = 0 :=
          MvPolynomial.esymm_eq_zero_of_card_lt (by simpa using Nat.lt_of_not_le ha)
        rw [hval, map_zero, hzero, map_zero]
  have hRightImage : ∀ b : ℕ, Φ (eRight b) =
      MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin n₂) R b) := by
    intro b
    by_cases hb0 : b = 0
    · subst hb0
      simp [eRight, Φ, φvars]
    · by_cases hb : b ≤ n₂
      · have hval : eRight b = MvPolynomial.X (Sum.inr ⟨b - 1, by omega⟩) := by
          simp [eRight, hb0, hb]
        rw [hval]
        change MvPolynomial.aeval φvars (MvPolynomial.X (Sum.inr ⟨b - 1, by omega⟩)) = _
        rw [MvPolynomial.aeval_X]
        change MvPolynomial.rename Sum.inr
          (MvPolynomial.esymm (Fin n₂) R ((⟨b - 1, by omega⟩ : Fin n₂).val + 1)) = _
        congr 1
        have hsub : (⟨b - 1, by omega⟩ : Fin n₂).val + 1 = b := by simp; omega
        rw [hsub]
      · have hval : eRight b = 0 := by simp [eRight, hb0, hb]
        have hzero : MvPolynomial.esymm (Fin n₂) R b = 0 :=
          MvPolynomial.esymm_eq_zero_of_card_lt (by simpa using Nat.lt_of_not_le hb)
        rw [hval, map_zero, hzero, map_zero]
  have hΦL : Φ (MvPolynomial.aeval (fun i : Fin (n₁ + n₂) =>
        ∑ p ∈ Finset.antidiagonal (i.val + 1), eLeft p.1 * eRight p.2)
        (Q.multiplicativeSequence (n₁ + n₂) k)) =
      MvPolynomial.aeval (fun i : Fin (n₁ + n₂) =>
        MvPolynomial.esymm (Fin n₁ ⊕ Fin n₂) R (i.val + 1))
        (Q.multiplicativeSequence (n₁ + n₂) k) := by
    rw [algHom_aeval]
    have hfun : (fun i : Fin (n₁ + n₂) =>
        Φ (∑ p ∈ Finset.antidiagonal (i.val + 1), eLeft p.1 * eRight p.2)) =
        (fun i : Fin (n₁ + n₂) =>
          MvPolynomial.esymm (Fin n₁ ⊕ Fin n₂) R (i.val + 1)) := by
      funext i
      rw [map_sum]
      simp only [map_mul, hLeftImage, hRightImage]
      exact (TauCeti.esymm_sum_type (σ := Fin n₁) (τ := Fin n₂) R (i.val + 1)).symm
    rw [hfun]
  have hΦR : Φ (∑ p ∈ Finset.antidiagonal k,
        MvPolynomial.rename Sum.inl (Q.multiplicativeSequence n₁ p.1) *
        MvPolynomial.rename Sum.inr (Q.multiplicativeSequence n₂ p.2)) =
      ∑ p ∈ Finset.antidiagonal k,
        MvPolynomial.rename Sum.inl
          (MvPolynomial.aeval (fun j : Fin n₁ => MvPolynomial.esymm (Fin n₁) R (j.val + 1))
            (Q.multiplicativeSequence n₁ p.1)) *
        MvPolynomial.rename Sum.inr
          (MvPolynomial.aeval (fun j : Fin n₂ => MvPolynomial.esymm (Fin n₂) R (j.val + 1))
            (Q.multiplicativeSequence n₂ p.2)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [map_mul]
    congr 1
    · change MvPolynomial.aeval φvars
        (MvPolynomial.rename Sum.inl (Q.multiplicativeSequence n₁ p.1)) = _
      rw [MvPolynomial.aeval_rename]
      have hcomp : (φvars ∘ Sum.inl) =
          (fun j : Fin n₁ => MvPolynomial.rename Sum.inl
            (MvPolynomial.esymm (Fin n₁) R (j.val + 1))) := rfl
      rw [hcomp]
      exact (algHom_aeval (MvPolynomial.rename Sum.inl)
        (fun j : Fin n₁ => MvPolynomial.esymm (Fin n₁) R (j.val + 1))
        (Q.multiplicativeSequence n₁ p.1)).symm
    · change MvPolynomial.aeval φvars
        (MvPolynomial.rename Sum.inr (Q.multiplicativeSequence n₂ p.2)) = _
      rw [MvPolynomial.aeval_rename]
      have hcomp : (φvars ∘ Sum.inr) =
          (fun j : Fin n₂ => MvPolynomial.rename Sum.inr
            (MvPolynomial.esymm (Fin n₂) R (j.val + 1))) := rfl
      rw [hcomp]
      exact (algHom_aeval (MvPolynomial.rename Sum.inr)
        (fun j : Fin n₂ => MvPolynomial.esymm (Fin n₂) R (j.val + 1))
        (Q.multiplicativeSequence n₂ p.2)).symm
  rw [hΦL, hΦR]
  exact multiplicativeSequence_whitney Q n₁ n₂ k

/-- The degree-`k` coefficient of `∏ᵢ Q(xᵢ t)` is homogeneous of ordinary degree `k` in the
variables `xᵢ`. -/
theorem isHomogeneous_coeff_prod_rescale_X {R : Type u} [CommRing R] {σ : Type*} [Fintype σ]
    (Q : PowerSeries R) (k : ℕ) :
    (PowerSeries.coeff k (∏ i : σ, PowerSeries.rescale (MvPolynomial.X i)
      (Q.map (algebraMap R (MvPolynomial σ R))))).IsHomogeneous k := by
  classical
  let f : σ → PowerSeries (MvPolynomial σ R) := fun i =>
    PowerSeries.rescale (MvPolynomial.X i) (Q.map (algebraMap R (MvPolynomial σ R)))
  have hsingle : ∀ (i : σ) (m : ℕ), (PowerSeries.coeff m (f i)).IsHomogeneous m := by
    intro i m
    dsimp only [f]
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map]
    have h1 : ((MvPolynomial.X i : MvPolynomial σ R) ^ m).IsHomogeneous m := by
      simpa using (MvPolynomial.isHomogeneous_X (R := R) i).pow m
    have h2 : (algebraMap R (MvPolynomial σ R) (PowerSeries.coeff m Q)).IsHomogeneous 0 := by
      simpa using MvPolynomial.isHomogeneous_C (σ := σ) (PowerSeries.coeff m Q)
    simpa [mul_comm] using h1.mul h2
  have hprod : ∀ (s : Finset σ) (m : ℕ),
      (PowerSeries.coeff m (∏ i ∈ s, f i)).IsHomogeneous m := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro m
      rw [Finset.prod_empty, PowerSeries.coeff_one]
      by_cases hm : m = 0
      · subst hm
        simpa using (MvPolynomial.isHomogeneous_one σ R)
      · simp [hm, MvPolynomial.isHomogeneous_zero]
    | insert a s ha ih =>
      intro m
      rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
      refine MvPolynomial.IsHomogeneous.sum _ _ m ?_
      intro p hp
      have hp' : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
      have h := (hsingle a p.1).mul (ih p.2)
      rwa [hp'] at h
  simpa [f] using hprod Finset.univ k

/-- The multiplicative sequence of a power series is weighted homogeneous: the variable `i : Fin r`
has weight `i + 1` and `Q.multiplicativeSequence r k` has weight `k`. -/
theorem isWeightedHomogeneous_multiplicativeSequence {R : Type u} [CommRing R]
    (Q : PowerSeries R) (r k : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (fun i : Fin r => (i : ℕ) + 1)
      (Q.multiplicativeSequence r k) k := by
  exact MvPolynomial.isWeightedHomogeneous_of_isHomogeneous_aeval
    (w := fun i : Fin r => (i : ℕ) + 1)
    (g := fun i : Fin r => MvPolynomial.esymm (Fin r) R ((i : ℕ) + 1))
    (fun i => MvPolynomial.isHomogeneous_esymm (R := R) ((i : ℕ) + 1))
    (algebraicIndependent_iff_injective_aeval.mp
      (MvPolynomial.algebraicIndependent_esymm (R := R) (σ := Fin r) (n := r)
        (by simp : r ≤ Fintype.card (Fin r))))
    (by
      rw [PowerSeries.aeval_esymm_multiplicativeSequence]
      exact isHomogeneous_coeff_prod_rescale_X Q k)

/-- Evaluation of the multiplicative-sequence Whitney identity in any commutative `ℚ`-algebra,
with the extended Chern families (`c₀ = 1`, `c_a = 0` above the rank). -/
theorem aeval_multiplicativeSequence_whitney {R : Type*} [CommSemiring R] [Algebra ℚ R]
    (Q : PowerSeries ℚ) (r₁ r₂ k : ℕ)
    (c₁ : Fin r₁ → R) (c₂ : Fin r₂ → R) (c : Fin (r₁ + r₂) → R)
    (h : ∀ i : Fin (r₁ + r₂), c i =
      ∑ p ∈ Finset.antidiagonal (i.val + 1),
        (if hp0 : p.1 = 0 then 1 else if hp : p.1 ≤ r₁ then c₁ ⟨p.1 - 1, by omega⟩ else 0) *
        (if hq0 : p.2 = 0 then 1 else if hq : p.2 ≤ r₂ then c₂ ⟨p.2 - 1, by omega⟩ else 0)) :
    MvPolynomial.aeval c (Q.multiplicativeSequence (r₁ + r₂) k) =
      ∑ p ∈ Finset.antidiagonal k,
        MvPolynomial.aeval c₁ (Q.multiplicativeSequence r₁ p.1) *
        MvPolynomial.aeval c₂ (Q.multiplicativeSequence r₂ p.2) := by
  classical
  let ψ : MvPolynomial (Fin r₁ ⊕ Fin r₂) ℚ →ₐ[ℚ] R :=
    MvPolynomial.aeval (Sum.elim c₁ c₂)
  let eL : ℕ → MvPolynomial (Fin r₁ ⊕ Fin r₂) ℚ := fun a =>
    if ha0 : a = 0 then 1 else if hp : a ≤ r₁ then MvPolynomial.X (Sum.inl ⟨a - 1, by omega⟩) else 0
  let eR : ℕ → MvPolynomial (Fin r₁ ⊕ Fin r₂) ℚ := fun b =>
    if hb0 : b = 0 then 1 else if hq : b ≤ r₂ then MvPolynomial.X (Sum.inr ⟨b - 1, by omega⟩) else 0
  have hL : ∀ a : ℕ, ψ (eL a) =
      if ha0 : a = 0 then (1 : R) else if hp : a ≤ r₁ then c₁ ⟨a - 1, by omega⟩ else 0 := by
    intro a
    by_cases ha : a = 0
    · subst ha
      simp [eL, ψ]
    · by_cases hp : a ≤ r₁
      · simp [eL, ψ, ha, hp]
      · simp [eL, ψ, ha, hp]
  have hR : ∀ b : ℕ, ψ (eR b) =
      if hb0 : b = 0 then (1 : R) else if hq : b ≤ r₂ then c₂ ⟨b - 1, by omega⟩ else 0 := by
    intro b
    by_cases hb : b = 0
    · subst hb
      simp [eR, ψ]
    · by_cases hq : b ≤ r₂
      · simp [eR, ψ, hb, hq]
      · simp [eR, ψ, hb, hq]
  have hψ : ψ (MvPolynomial.aeval (fun i : Fin (r₁ + r₂) =>
        ∑ p ∈ Finset.antidiagonal (i.val + 1), eL p.1 * eR p.2)
        (Q.multiplicativeSequence (r₁ + r₂) k)) =
      MvPolynomial.aeval c (Q.multiplicativeSequence (r₁ + r₂) k) := by
    rw [algHom_aeval]
    have hgc : (fun i : Fin (r₁ + r₂) =>
        ψ (∑ p ∈ Finset.antidiagonal (i.val + 1), eL p.1 * eR p.2)) = c := by
      funext i
      rw [map_sum]
      simp only [map_mul, hL, hR]
      exact (h i).symm
    rw [hgc]
  have hψR : ψ (∑ p ∈ Finset.antidiagonal k,
        MvPolynomial.rename Sum.inl (Q.multiplicativeSequence r₁ p.1) *
        MvPolynomial.rename Sum.inr (Q.multiplicativeSequence r₂ p.2)) =
      ∑ p ∈ Finset.antidiagonal k,
        MvPolynomial.aeval c₁ (Q.multiplicativeSequence r₁ p.1) *
        MvPolynomial.aeval c₂ (Q.multiplicativeSequence r₂ p.2) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [map_mul]
    congr 1
    · change MvPolynomial.aeval (Sum.elim c₁ c₂)
        (MvPolynomial.rename Sum.inl (Q.multiplicativeSequence r₁ p.1)) = _
      rw [MvPolynomial.aeval_rename]
      rfl
    · change MvPolynomial.aeval (Sum.elim c₁ c₂)
        (MvPolynomial.rename Sum.inr (Q.multiplicativeSequence r₂ p.2)) = _
      rw [MvPolynomial.aeval_rename]
      rfl
  have hpoly : MvPolynomial.aeval (fun i : Fin (r₁ + r₂) =>
        ∑ p ∈ Finset.antidiagonal (i.val + 1), eL p.1 * eR p.2)
        (Q.multiplicativeSequence (r₁ + r₂) k) =
      ∑ p ∈ Finset.antidiagonal k,
        MvPolynomial.rename Sum.inl (Q.multiplicativeSequence r₁ p.1) *
        MvPolynomial.rename Sum.inr (Q.multiplicativeSequence r₂ p.2) := by
    simpa only [eL, eR] using multiplicativeSequence_whitney_poly (R := ℚ) Q r₁ r₂ k
  rw [← hψ, ← hψR]
  exact congrArg ψ hpoly

/-- The coefficient of the Todd operation series acting on a homogeneous class, expressed as the
corresponding evaluation of the multiplicative-sequence polynomial in any commutative subalgebra
of the endomorphism ring containing the Chern operations. -/
theorem stackToddOperationSeries_coeff_apply
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (B : Subalgebra ℚ (Module.End ℚ (DirectSum ℤ fun d => rationalChowGroup Y.X d)))
    [IsMulCommutative B]
    (hB : Algebra.adjoin ℚ (Set.range fun i : Fin r =>
        chernOperationTotal Y hY F r hF (i + 1)) ≤ B)
    (y : Fin r → B)
    (hy : ∀ i, (y i).val = chernOperationTotal Y hY F r hF (i + 1))
    (j : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m) :
    PowerSeries.coeff j (stackToddOperationSeries Y hY F r hF)
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))
        (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))
          ((MvPolynomial.aeval y ((bernoulli'PowerSeries ℚ).multiplicativeSequence r j)).val
            (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ))) := by
  classical
  let A := Algebra.adjoin ℚ (Set.range fun i : Fin r =>
    chernOperationTotal Y hY F r hF (i + 1))
  haveI : IsMulCommutative A := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact chernOperationTotal_commute Y hY F F r r hF hF (a.val + 1) (b.val + 1)
  let x : Fin r → A := fun i =>
    ⟨chernOperationTotal Y hY F r hF (i + 1), Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hval : (MvPolynomial.aeval x
        ((bernoulli'PowerSeries ℚ).multiplicativeSequence r j)).val =
      (MvPolynomial.aeval y
        ((bernoulli'PowerSeries ℚ).multiplicativeSequence r j)).val := by
    let inc : A →ₐ[ℚ] B := Subalgebra.inclusion hB
    have h := algHom_aeval inc x ((bernoulli'PowerSeries ℚ).multiplicativeSequence r j)
    have hy' : (fun i => inc (x i)) = y := by
      funext i
      apply Subtype.ext
      exact (hy i).symm
    rw [hy'] at h
    exact congrArg Subtype.val h
  rw [stackToddOperationSeries_def, PowerSeries.coeff_mk, DirectSum.toModule_lof]
  simp only [LinearMap.comp_apply]
  rw [(dmStackChernCharacter_def Y hY).2.1 F r hF j m]
  rw [chernPolynomialOperation_apply Y hY F r hF
    ((bernoulli'PowerSeries ℚ).multiplicativeSequence r j) j m γ]
  rw [hval]

/-- Evaluating a weighted homogeneous polynomial at degree-lowering endomorphisms lowers degree
by its weighted degree: the evaluation maps `CH_d` into `CH_{d - m}`. -/
theorem aeval_weightedHomogeneous_lowers
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    {r m : ℕ}
    {B : Subalgebra ℚ (Module.End ℚ
      (DirectSum ℤ fun d => rationalChowGroup Y.X d))}
    [IsMulCommutative B]
    (y : Fin r → B)
    (hy : ∀ (i : Fin r) (d : ℤ) (γ : rationalChowGroup Y.X d),
      (y i).val (DirectSum.lof ℚ ℤ (fun e => rationalChowGroup Y.X e) d γ) =
        DirectSum.lof ℚ ℤ (fun e => rationalChowGroup Y.X e)
          (d - ((((i : ℕ) + 1 : ℕ)) : ℤ))
          (DirectSum.component ℚ ℤ (fun e => rationalChowGroup Y.X e)
            (d - ((((i : ℕ) + 1 : ℕ)) : ℤ))
            ((y i).val (DirectSum.lof ℚ ℤ (fun e => rationalChowGroup Y.X e) d γ))))
    (P : MvPolynomial (Fin r) ℚ)
    (hP : P.IsWeightedHomogeneous (fun i : Fin r => (i : ℕ) + 1) m)
    (d : ℤ) (γ : rationalChowGroup Y.X d) :
    (MvPolynomial.aeval y P).val
        (DirectSum.lof ℚ ℤ (fun e => rationalChowGroup Y.X e) d γ) =
      DirectSum.lof ℚ ℤ (fun e => rationalChowGroup Y.X e) (d - (m : ℤ))
        (DirectSum.component ℚ ℤ (fun e => rationalChowGroup Y.X e) (d - (m : ℤ))
          ((MvPolynomial.aeval y P).val
            (DirectSum.lof ℚ ℤ (fun e => rationalChowGroup Y.X e) d γ))) := by
  classical
  let A : ℤ → Type _ := fun e => rationalChowGroup Y.X e
  let M := DirectSum ℤ A
  let lof : ∀ e : ℤ, A e →ₗ[ℚ] M := fun e => DirectSum.lof ℚ ℤ A e
  let comp : ∀ e : ℤ, M →ₗ[ℚ] A e := fun e => DirectSum.component ℚ ℤ A e
  let Low : Module.End ℚ M → ℤ → Prop := fun T j =>
    ∀ (n : ℤ) (x : A n), T (lof n x) = lof (n - j) (comp (n - j) (T (lof n x)))
  have hlof_comp_cast : ∀ {a b : ℤ}, a = b → ∀ X : M,
      lof b (comp b X) = lof a (comp a X) := by
    intro a b h X
    cases h
    rfl
  have hlow_zero : ∀ j, Low 0 j := by
    intro j n x
    simp [lof, comp]
  have hlow_one : Low 1 0 := by
    intro n x
    change lof n x = lof (n - 0) (comp (n - 0) (lof n x))
    rw [sub_zero]
    rw [DirectSum.component.lof_self]
  have hlow_add : ∀ {T S : Module.End ℚ M} {j : ℤ},
      Low T j → Low S j → Low (T + S) j := by
    intro T S j hT hS n x
    change T (lof n x) + S (lof n x) =
      lof (n - j) (comp (n - j) (T (lof n x) + S (lof n x)))
    rw [map_add, map_add]
    rw [← hT n x, ← hS n x]
  have hlow_smul : ∀ (c : ℚ) {T : Module.End ℚ M} {j : ℤ},
      Low T j → Low (c • T) j := by
    intro c T j hT n x
    change c • T (lof n x) = lof (n - j) (comp (n - j) (c • T (lof n x)))
    rw [map_smul, map_smul]
    rw [← hT n x]
  have hlow_mul : ∀ {T S : Module.End ℚ M} {j l : ℤ},
      Low T j → Low S l → Low (T * S) (j + l) := by
    intro T S j l hT hS n x
    change T (S (lof n x)) = lof (n - (j + l)) (comp (n - (j + l)) (T (S (lof n x))))
    rw [hS n x]
    exact Eq.trans (hT (n - l) (comp (n - l) (S (lof n x))))
      (hlof_comp_cast (a := n - l - j) (b := n - (j + l)) (by omega) _).symm
  have hlow_pow : ∀ {T : Module.End ℚ M} {j : ℤ} (k : ℕ),
      Low T j → Low (T ^ k) ((k : ℤ) * j) := by
    intro T j k hT
    induction k with
    | zero => simpa using hlow_one
    | succ k ih =>
      rw [pow_succ]
      have hk : (((k + 1 : ℕ) : ℤ) * j) = (k : ℤ) * j + j := by push_cast; ring
      rw [hk]
      exact hlow_mul ih hT
  have hlow_prod : ∀ (s : Finset (Fin r)) (e : Fin r → ℕ),
      Low ((↑(∏ i ∈ s, y i ^ e i) : B) : Module.End ℚ M)
        (∑ i ∈ s, (e i : ℤ) * (((i : ℕ) : ℤ) + 1)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro e
      simp only [Finset.sum_empty]
      simpa using hlow_one
    | insert a s ha ih =>
      intro e
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have h1 : Low (((y a ^ e a : B) : Module.End ℚ M))
          (((e a : ℕ) : ℤ) * (((a : ℕ) : ℤ) + 1)) := by
        have hpow := hlow_pow (e a) (hy a)
        simpa [Subalgebra.coe_pow] using hpow
      have h2 := ih e
      rw [Subalgebra.coe_mul]
      exact hlow_mul h1 h2
  have hlow_mono : ∀ (v : Fin r →₀ ℕ) (c : ℚ),
      Low ((MvPolynomial.aeval y (MvPolynomial.monomial v c)).val)
        ((Finsupp.weight (fun i : Fin r => (i : ℕ) + 1) v : ℕ) : ℤ) := by
    intro v c
    have hweight_cast :
        ((Finsupp.weight (fun i : Fin r => (i : ℕ) + 1) v : ℕ) : ℤ) =
          ∑ i ∈ v.support, ((v i : ℕ) : ℤ) * (((i : ℕ) : ℤ) + 1) := by
      rw [Finsupp.weight_apply]
      simp [Finsupp.sum, Nat.cast_sum, Nat.cast_mul]
    rw [hweight_cast]
    have hcoe : ((MvPolynomial.aeval y (MvPolynomial.monomial v c)).val) =
        c • ((↑(∏ i ∈ v.support, y i ^ v i) : B) : Module.End ℚ M) := by
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C]
      have hprod : MvPolynomial.aeval y
          (v.prod fun n e => (MvPolynomial.X n : MvPolynomial (Fin r) ℚ) ^ e) =
          ∏ i ∈ v.support, y i ^ v i := by
        rw [show (v.prod fun n e => (MvPolynomial.X n : MvPolynomial (Fin r) ℚ) ^ e) =
            MvPolynomial.monomial v 1 from by
          rw [MvPolynomial.monomial_eq]
          simp]
        rw [MvPolynomial.aeval_monomial]
        simp [Finsupp.prod]
      rw [hprod, Subalgebra.coe_mul]
      rw [show ((algebraMap ℚ B c : B) : Module.End ℚ M) =
          algebraMap ℚ (Module.End ℚ M) c by rfl]
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [hcoe]
    exact hlow_smul c (hlow_prod v.support v)
  have hlow_sum : ∀ (s : Finset (Fin r →₀ ℕ)) (H : (Fin r →₀ ℕ) → Module.End ℚ M) (j : ℤ),
      (∀ v ∈ s, Low (H v) j) → Low (∑ v ∈ s, H v) j := by
    intro s H j hH
    induction s using Finset.induction_on with
    | empty => simpa using hlow_zero j
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hlow_add (hH a (Finset.mem_insert_self a s))
        (ih (fun v hv => hH v (Finset.mem_insert_of_mem hv)))
  have hPsum : Low ((MvPolynomial.aeval y P).val) (m : ℤ) := by
    rw [MvPolynomial.as_sum P, map_sum]
    change Low (B.val (∑ v ∈ P.support,
      MvPolynomial.aeval y (MvPolynomial.monomial v (P.coeff v)))) (m : ℤ)
    rw [map_sum]
    apply hlow_sum
    intro v hv
    have hcoeff : P.coeff v ≠ 0 := MvPolynomial.mem_support_iff.mp hv
    have hweight : Finsupp.weight (fun i : Fin r => (i : ℕ) + 1) v = m := hP hcoeff
    have hmono := hlow_mono v (P.coeff v)
    rwa [hweight] at hmono
  exact hPsum d γ

/-- Full Whitney multiplicativity of `stackToddOperationSeries` for arbitrary constant ranks
`r'` and `r''`: a short exact sequence `0 → E' → E → E'' → 0` gives
`Td(E) = Td(E') · Td(E'')`. -/
theorem stackToddOperationSeries_whitney
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (E' E E'' : StackFiniteLocallyFreeModule Y.X) (r' r'' : ℕ)
    (hE' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E'.pullback x).rank t = r')
    (hE : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r' + r'')
    (hE'' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E''.pullback x).rank t = r'')
    (f : stackFiniteLocallyFree_toEtale E' ⟶ stackFiniteLocallyFree_toEtale E)
    (g : stackFiniteLocallyFree_toEtale E ⟶ stackFiniteLocallyFree_toEtale E'')
    (w : f ≫ g = 0) (hseq : (ShortComplex.mk f g w).ShortExact) :
    stackToddOperationSeries Y hY E (r' + r'') hE =
      stackToddOperationSeries Y hY E' r' hE' * stackToddOperationSeries Y hY E'' r'' hE'' := by
  classical
  let A : ℤ → Type _ := fun d => rationalChowGroup Y.X d
  let M := DirectSum ℤ A
  let Q := bernoulli'PowerSeries ℚ
  let cE : Fin (r' + r'') → Module.End ℚ M := fun i =>
    chernOperationTotal Y hY E (r' + r'') hE (i.val + 1)
  let cE' : Fin r' → Module.End ℚ M := fun i =>
    chernOperationTotal Y hY E' r' hE' (i.val + 1)
  let cE'' : Fin r'' → Module.End ℚ M := fun i =>
    chernOperationTotal Y hY E'' r'' hE'' (i.val + 1)
  let gen : Fin (r' + r'') ⊕ (Fin r' ⊕ Fin r'') → Module.End ℚ M :=
    Sum.elim cE (Sum.elim cE' cE'')
  let B : Subalgebra ℚ (Module.End ℚ M) := Algebra.adjoin ℚ (Set.range gen)
  haveI hBcomm : IsMulCommutative B := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    rcases a with i | (i | i) <;> rcases b with j | (j | j)
    · exact chernOperationTotal_commute Y hY E E (r' + r'') (r' + r'') hE hE
        (i.val + 1) (j.val + 1)
    · exact chernOperationTotal_commute Y hY E E' (r' + r'') r' hE hE'
        (i.val + 1) (j.val + 1)
    · exact chernOperationTotal_commute Y hY E E'' (r' + r'') r'' hE hE''
        (i.val + 1) (j.val + 1)
    · exact chernOperationTotal_commute Y hY E' E r' (r' + r'') hE' hE
        (i.val + 1) (j.val + 1)
    · exact chernOperationTotal_commute Y hY E' E' r' r' hE' hE'
        (i.val + 1) (j.val + 1)
    · exact chernOperationTotal_commute Y hY E' E'' r' r'' hE' hE''
        (i.val + 1) (j.val + 1)
    · exact chernOperationTotal_commute Y hY E'' E r'' (r' + r'') hE'' hE
        (i.val + 1) (j.val + 1)
    · exact chernOperationTotal_commute Y hY E'' E' r'' r' hE'' hE'
        (i.val + 1) (j.val + 1)
    · exact chernOperationTotal_commute Y hY E'' E'' r'' r'' hE'' hE''
        (i.val + 1) (j.val + 1)
  let eE : Fin (r' + r'') → B := fun i =>
    ⟨cE i, Algebra.subset_adjoin ⟨Sum.inl i, rfl⟩⟩
  let eE' : Fin r' → B := fun i =>
    ⟨cE' i, Algebra.subset_adjoin ⟨Sum.inr (Sum.inl i), rfl⟩⟩
  let eE'' : Fin r'' → B := fun i =>
    ⟨cE'' i, Algebra.subset_adjoin ⟨Sum.inr (Sum.inr i), rfl⟩⟩
  have hzeroE : chernOperationTotal Y hY E (r' + r'') hE 0 = 1 :=
    chernOperationTotal_zero_dm_stacks Y hY E (r' + r'') hE
  have hzeroE' : chernOperationTotal Y hY E' r' hE' 0 = 1 :=
    chernOperationTotal_zero_dm_stacks Y hY E' r' hE'
  have hzeroE'' : chernOperationTotal Y hY E'' r'' hE'' 0 = 1 :=
    chernOperationTotal_zero_dm_stacks Y hY E'' r'' hE''
  have hgt : ∀ (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
      (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = r)
      (j : ℕ), r < j → chernOperationTotal Y hY F r hF j = 0 := by
    intro F r hF j hj
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro γ
    simp only [LinearMap.comp_apply]
    rw [chernOperationTotal_lof, chernOperationRankBound Y hY F r hF j hj m γ]
    simp
  have hwhitney : ∀ k : ℕ, chernOperationTotal Y hY E (r' + r'') hE k =
      ∑ p ∈ Finset.antidiagonal k,
        chernOperationTotal Y hY E' r' hE' p.1 *
          chernOperationTotal Y hY E'' r'' hE'' p.2 :=
    ((chernOperations_whitney Y hY).2 E' E E'' r' (r' + r'') r'' hE' hE hE'' f g w hseq).1
  have hmix : ∀ i : Fin (r' + r''), eE i =
      ∑ p ∈ Finset.antidiagonal (i.val + 1),
        (if hp0 : p.1 = 0 then (1 : B) else if hp : p.1 ≤ r' then
            eE' ⟨p.1 - 1, by omega⟩ else 0) *
        (if hq0 : p.2 = 0 then (1 : B) else if hq : p.2 ≤ r'' then
            eE'' ⟨p.2 - 1, by omega⟩ else 0) := by
    intro i
    have hleft_ext : ∀ a : ℕ,
        (((if hp0 : a = 0 then (1 : B) else if hp : a ≤ r' then
            eE' ⟨a - 1, by omega⟩ else 0) : B) : Module.End ℚ M) =
          chernOperationTotal Y hY E' r' hE' a := by
      intro a
      by_cases hp0 : a = 0
      · subst hp0
        have h1 : (((if hp0 : (0 : ℕ) = 0 then (1 : B) else if hp : (0 : ℕ) ≤ r' then
            eE' ⟨0 - 1, by omega⟩ else 0) : B) : Module.End ℚ M) = 1 := by simp
        rw [h1, hzeroE']
      · by_cases hp : a ≤ r'
        · have hv : (⟨a - 1, by omega⟩ : Fin r').val + 1 = a := by simp; omega
          have h1 : (((if hp0 : a = 0 then (1 : B) else if hp : a ≤ r' then
              eE' ⟨a - 1, by omega⟩ else 0) : B) : Module.End ℚ M) =
              chernOperationTotal Y hY E' r' hE'
                ((⟨a - 1, by omega⟩ : Fin r').val + 1) := by
            simp [eE', cE', hp0, hp]
          rw [h1, hv]
        · have h1 : (((if hp0 : a = 0 then (1 : B) else if hp : a ≤ r' then
              eE' ⟨a - 1, by omega⟩ else 0) : B) : Module.End ℚ M) = 0 := by
            simp [hp0, hp]
          rw [h1]
          exact (hgt E' r' hE' a (by omega)).symm
    have hright_ext : ∀ a : ℕ,
        (((if hq0 : a = 0 then (1 : B) else if hq : a ≤ r'' then
            eE'' ⟨a - 1, by omega⟩ else 0) : B) : Module.End ℚ M) =
          chernOperationTotal Y hY E'' r'' hE'' a := by
      intro a
      by_cases hq0 : a = 0
      · subst hq0
        have h1 : (((if hq0 : (0 : ℕ) = 0 then (1 : B) else if hq : (0 : ℕ) ≤ r'' then
            eE'' ⟨0 - 1, by omega⟩ else 0) : B) : Module.End ℚ M) = 1 := by simp
        rw [h1, hzeroE'']
      · by_cases hq : a ≤ r''
        · have hv : (⟨a - 1, by omega⟩ : Fin r'').val + 1 = a := by simp; omega
          have h1 : (((if hq0 : a = 0 then (1 : B) else if hq : a ≤ r'' then
              eE'' ⟨a - 1, by omega⟩ else 0) : B) : Module.End ℚ M) =
              chernOperationTotal Y hY E'' r'' hE''
                ((⟨a - 1, by omega⟩ : Fin r'').val + 1) := by
            simp [eE'', cE'', hq0, hq]
          rw [h1, hv]
        · have h1 : (((if hq0 : a = 0 then (1 : B) else if hq : a ≤ r'' then
              eE'' ⟨a - 1, by omega⟩ else 0) : B) : Module.End ℚ M) = 0 := by
            simp [hq0, hq]
          rw [h1]
          exact (hgt E'' r'' hE'' a (by omega)).symm
    apply Subtype.ext
    change chernOperationTotal Y hY E (r' + r'') hE (i.val + 1) =
      B.val (∑ p ∈ Finset.antidiagonal (i.val + 1),
        (if hp0 : p.1 = 0 then (1 : B) else if hp : p.1 ≤ r' then
            eE' ⟨p.1 - 1, by omega⟩ else 0) *
        (if hq0 : p.2 = 0 then (1 : B) else if hq : p.2 ≤ r'' then
            eE'' ⟨p.2 - 1, by omega⟩ else 0))
    rw [map_sum]
    rw [hwhitney (i.val + 1)]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [map_mul]
    simp only [Subalgebra.val_apply]
    rw [hleft_ext p.1, hright_ext p.2]
  have haeval_whitney : ∀ k : ℕ,
      MvPolynomial.aeval eE (Q.multiplicativeSequence (r' + r'') k) =
        ∑ p ∈ Finset.antidiagonal k,
          MvPolynomial.aeval eE' (Q.multiplicativeSequence r' p.1) *
          MvPolynomial.aeval eE'' (Q.multiplicativeSequence r'' p.2) := by
    intro k
    exact aeval_multiplicativeSequence_whitney Q r' r'' k eE' eE'' eE hmix
  have haeval_whitney_val : ∀ k : ℕ,
      (MvPolynomial.aeval eE (Q.multiplicativeSequence (r' + r'') k)).val =
        ∑ p ∈ Finset.antidiagonal k,
          (MvPolynomial.aeval eE' (Q.multiplicativeSequence r' p.1)).val *
          (MvPolynomial.aeval eE'' (Q.multiplicativeSequence r'' p.2)).val := by
    intro k
    change B.val (MvPolynomial.aeval eE (Q.multiplicativeSequence (r' + r'') k)) =
      ∑ p ∈ Finset.antidiagonal k,
        (MvPolynomial.aeval eE' (Q.multiplicativeSequence r' p.1)).val *
        (MvPolynomial.aeval eE'' (Q.multiplicativeSequence r'' p.2)).val
    rw [haeval_whitney k, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [map_mul]
    simp only [Subalgebra.val_apply]
  have hBleE : Algebra.adjoin ℚ (Set.range fun i : Fin (r' + r'') =>
      chernOperationTotal Y hY E (r' + r'') hE (i + 1)) ≤ B := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact Algebra.subset_adjoin ⟨Sum.inl i, rfl⟩
  have hBleE' : Algebra.adjoin ℚ (Set.range fun i : Fin r' =>
      chernOperationTotal Y hY E' r' hE' (i + 1)) ≤ B := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact Algebra.subset_adjoin ⟨Sum.inr (Sum.inl i), rfl⟩
  have hBleE'' : Algebra.adjoin ℚ (Set.range fun i : Fin r'' =>
      chernOperationTotal Y hY E'' r'' hE'' (i + 1)) ≤ B := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact Algebra.subset_adjoin ⟨Sum.inr (Sum.inr i), rfl⟩
  have hcoeffE : ∀ (k : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m),
      PowerSeries.coeff k (stackToddOperationSeries Y hY E (r' + r'') hE)
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
          (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
            ((MvPolynomial.aeval eE (Q.multiplicativeSequence (r' + r'') k)).val
              (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ))) := by
    intro k m γ
    exact stackToddOperationSeries_coeff_apply Y hY E (r' + r'') hE B hBleE eE
      (fun i => rfl) k m γ
  have hcoeffE' : ∀ (k : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m),
      PowerSeries.coeff k (stackToddOperationSeries Y hY E' r' hE')
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
          (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
            ((MvPolynomial.aeval eE' (Q.multiplicativeSequence r' k)).val
              (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ))) := by
    intro k m γ
    exact stackToddOperationSeries_coeff_apply Y hY E' r' hE' B hBleE' eE'
      (fun i => rfl) k m γ
  have hcoeffE'' : ∀ (k : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m),
      PowerSeries.coeff k (stackToddOperationSeries Y hY E'' r'' hE'')
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
          (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
            ((MvPolynomial.aeval eE'' (Q.multiplicativeSequence r'' k)).val
              (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ))) := by
    intro k m γ
    exact stackToddOperationSeries_coeff_apply Y hY E'' r'' hE'' B hBleE'' eE''
      (fun i => rfl) k m γ
  have hlowE : ∀ (k : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m),
      (MvPolynomial.aeval eE (Q.multiplicativeSequence (r' + r'') k)).val
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
          (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
            ((MvPolynomial.aeval eE (Q.multiplicativeSequence (r' + r'') k)).val
              (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ))) := by
    intro k m γ
    exact aeval_weightedHomogeneous_lowers Y (B := B) eE
      (by
        intro i d γ
        change (chernOperationTotal Y hY E (r' + r'') hE (i.val + 1))
          (DirectSum.lof ℚ ℤ (fun e => rationalChowGroup Y.X e) d γ) = _
        rw [chernOperationTotal_lof, DirectSum.component.lof_self])
      (Q.multiplicativeSequence (r' + r'') k)
      (isWeightedHomogeneous_multiplicativeSequence Q (r' + r'') k) m γ
  have hlowE' : ∀ (k : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m),
      (MvPolynomial.aeval eE' (Q.multiplicativeSequence r' k)).val
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
          (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
            ((MvPolynomial.aeval eE' (Q.multiplicativeSequence r' k)).val
              (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ))) := by
    intro k m γ
    exact aeval_weightedHomogeneous_lowers Y (B := B) eE'
      (by
        intro i d γ
        change (chernOperationTotal Y hY E' r' hE' (i.val + 1))
          (DirectSum.lof ℚ ℤ (fun e => rationalChowGroup Y.X e) d γ) = _
        rw [chernOperationTotal_lof, DirectSum.component.lof_self])
      (Q.multiplicativeSequence r' k)
      (isWeightedHomogeneous_multiplicativeSequence Q r' k) m γ
  have hlowE'' : ∀ (k : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m),
      (MvPolynomial.aeval eE'' (Q.multiplicativeSequence r'' k)).val
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
          (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
            ((MvPolynomial.aeval eE'' (Q.multiplicativeSequence r'' k)).val
              (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ))) := by
    intro k m γ
    exact aeval_weightedHomogeneous_lowers Y (B := B) eE''
      (by
        intro i d γ
        change (chernOperationTotal Y hY E'' r'' hE'' (i.val + 1))
          (DirectSum.lof ℚ ℤ (fun e => rationalChowGroup Y.X e) d γ) = _
        rw [chernOperationTotal_lof, DirectSum.component.lof_self])
      (Q.multiplicativeSequence r'' k)
      (isWeightedHomogeneous_multiplicativeSequence Q r'' k) m γ
  apply PowerSeries.ext
  intro k
  apply DirectSum.linearMap_ext
  intro m
  apply LinearMap.ext
  intro γ
  simp only [LinearMap.comp_apply]
  have hR : PowerSeries.coeff k (stackToddOperationSeries Y hY E' r' hE' *
        stackToddOperationSeries Y hY E'' r'' hE'')
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
      ∑ p ∈ Finset.antidiagonal k,
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
          (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
            ((MvPolynomial.aeval eE' (Q.multiplicativeSequence r' p.1)).val
              ((MvPolynomial.aeval eE'' (Q.multiplicativeSequence r'' p.2)).val
                (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)))) := by
    rw [PowerSeries.coeff_mul]
    simp only [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [hcoeffE'' p.2 m γ]
    rw [hcoeffE' p.1 (m - (p.2 : ℤ)) _]
    rw [← hlowE'' p.2 m γ]
    have hdeg : (m - (p.2 : ℤ)) - (p.1 : ℤ) = m - (k : ℤ) := by
      have hp' : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
      omega
    rw [hdeg]
  have hL : PowerSeries.coeff k (stackToddOperationSeries Y hY E (r' + r'') hE)
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
      ∑ p ∈ Finset.antidiagonal k,
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
          (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
            ((MvPolynomial.aeval eE' (Q.multiplicativeSequence r' p.1)).val
              ((MvPolynomial.aeval eE'' (Q.multiplicativeSequence r'' p.2)).val
                (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)))) := by
    rw [hcoeffE k m γ, haeval_whitney_val k]
    have hsum_apply : (∑ p ∈ Finset.antidiagonal k,
        (MvPolynomial.aeval eE' (Q.multiplicativeSequence r' p.1)).val *
          (MvPolynomial.aeval eE'' (Q.multiplicativeSequence r'' p.2)).val)
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
        ∑ p ∈ Finset.antidiagonal k,
          (MvPolynomial.aeval eE' (Q.multiplicativeSequence r' p.1)).val
            ((MvPolynomial.aeval eE'' (Q.multiplicativeSequence r'' p.2)).val
              (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)) := by
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [hsum_apply]
    simp only [map_sum]
  rw [hL, hR]

/-- Line-bundle Todd expansion for the dual of a rank-1 module, giving `bernoulli j / j!`
times `c₁(F)^j`. -/
theorem stackToddOperationSeries_coeff_rank_one_dual
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = 1)
    (hFdual : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_dual F).pullback x).rank t = 1)
    (j : ℕ) :
    PowerSeries.coeff j (stackToddOperationSeries Y hY (stackFiniteLocallyFree_dual F) 1 hFdual) =
      (bernoulli j / (j.factorial : ℚ)) • (chernOperationTotal Y hY F 1 hF 1 ^ j) := by
  classical
  have hlof_comp_cast : ∀ {a b : ℤ}, a = b → ∀ X : DirectSum ℤ (fun d => rationalChowGroup Y.X d),
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) b
          (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) b X) =
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) a
          (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) a X) := by
    intro a b h X
    cases h
    rfl
  have hdualChern : chernOperationTotal Y hY (stackFiniteLocallyFree_dual F) 1 hFdual 1 =
      - chernOperationTotal Y hY F 1 hF 1 := by
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro γ
    simp only [LinearMap.comp_apply]
    haveI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale F) :=
      etaleModuleHasRank_one_isInvertible _
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F 1 hF)
    haveI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual F)) :=
      etaleModuleHasRank_one_isInvertible _
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 (stackFiniteLocallyFree_dual F) 1 hFdual)
    rw [chernOperationTotal_lof]
    rw [LinearMap.neg_apply, chernOperationTotal_lof]
    rw [(chernOperationsDMStacks_rank_one Y hY (stackFiniteLocallyFree_dual F) hFdual
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual F)) (Iso.refl _) m γ).1]
    rw [(chernOperationsDMStacks_rank_one Y hY F hF
      (stackFiniteLocallyFree_toEtale F) (Iso.refl _) m γ).1]
    rw [firstChernChowOperation_toEtale_dual Y hY F hF m γ]
    simp
  have hpow : ∀ (n : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m),
      (chernOperationTotal Y hY F 1 hF 1 ^ n)
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (n : ℤ))
          (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (n : ℤ))
            ((chernOperationTotal Y hY F 1 hF 1 ^ n)
              (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ))) := by
    intro n
    induction n with
    | zero =>
      intro m γ
      simp only [pow_zero, Module.End.one_apply]
      rw [show m - ((0 : ℕ) : ℤ) = m by norm_num, DirectSum.component.lof_self]
    | succ n ih =>
      intro m γ
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih m γ]
      rw [chernOperationTotal_lof]
      have hcast : m - (n : ℤ) - ((1 : ℕ) : ℤ) = m - ((n + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [hlof_comp_cast (a := m - (n : ℤ) - ((1 : ℕ) : ℤ))
        (b := m - ((n + 1 : ℕ) : ℤ)) hcast]
      rw [DirectSum.component.lof_self]
  have hnegpow : ((-chernOperationTotal Y hY F 1 hF 1 :
        Module.End ℚ (DirectSum ℤ (fun d => rationalChowGroup Y.X d))) ^ j) =
      ((-1 : ℚ) ^ j) • (chernOperationTotal Y hY F 1 hF 1 ^ j) := by
    have hv : (-chernOperationTotal Y hY F 1 hF 1 :
        Module.End ℚ (DirectSum ℤ (fun d => rationalChowGroup Y.X d))) =
        (-1 : ℚ) • chernOperationTotal Y hY F 1 hF 1 :=
      (neg_one_smul ℚ (chernOperationTotal Y hY F 1 hF 1)).symm
    rw [hv, smul_pow]
  apply DirectSum.linearMap_ext
  intro m
  apply LinearMap.ext
  intro γ
  simp only [LinearMap.comp_apply]
  have hRHS : ((bernoulli j / (j.factorial : ℚ)) •
        chernOperationTotal Y hY F 1 hF 1 ^ j)
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))
        ((bernoulli j / (j.factorial : ℚ)) •
          DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))
            ((chernOperationTotal Y hY F 1 hF 1 ^ j)
              (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ))) := by
    calc ((bernoulli j / (j.factorial : ℚ)) •
          chernOperationTotal Y hY F 1 hF 1 ^ j)
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)
        = (bernoulli j / (j.factorial : ℚ)) •
            ((chernOperationTotal Y hY F 1 hF 1 ^ j)
              (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)) := by
          rw [LinearMap.smul_apply]
      _ = (bernoulli j / (j.factorial : ℚ)) •
            (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))
              (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))
                ((chernOperationTotal Y hY F 1 hF 1 ^ j)
                  (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)))) := by
          exact congrArg (fun x => (bernoulli j / (j.factorial : ℚ)) • x) (hpow j m γ)
      _ = DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))
            ((bernoulli j / (j.factorial : ℚ)) •
              DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))
                ((chernOperationTotal Y hY F 1 hF 1 ^ j)
                  (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ))) := by
          rw [map_smul]
  have hLHS : PowerSeries.coeff j
        (stackToddOperationSeries Y hY (stackFiniteLocallyFree_dual F) 1 hFdual)
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))
        (((bernoulli' j / (j.factorial : ℚ)) * ((-1 : ℚ) ^ j)) •
          DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))
            ((chernOperationTotal Y hY F 1 hF 1 ^ j)
              (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ))) := by
    rw [stackToddOperationSeries_coeff_rank_one Y hY (stackFiniteLocallyFree_dual F) hFdual j m γ]
    have hcoeff : PowerSeries.coeff j (bernoulli'PowerSeries ℚ) =
        bernoulli' j / (j.factorial : ℚ) := by
      rw [TauCeti.coeff_bernoulli'PowerSeries]
      simp
    rw [hcoeff, hdualChern, hnegpow]
    congr 1
    rw [LinearMap.smul_apply]
    rw [map_smul]
    rw [smul_smul]
  have hscalar : (bernoulli' j / (j.factorial : ℚ)) * ((-1 : ℚ) ^ j) =
      bernoulli j / (j.factorial : ℚ) := by
    rw [bernoulli'_eq_bernoulli]
    have hsign : ((-1 : ℚ) ^ j) * ((-1 : ℚ) ^ j) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc ((-1 : ℚ) ^ j * bernoulli j / ↑j.factorial) * (-1 : ℚ) ^ j
        = (((-1 : ℚ) ^ j * (-1 : ℚ) ^ j) * bernoulli j) / ↑j.factorial := by ring
      _ = bernoulli j / ↑j.factorial := by rw [hsign, one_mul]
  rw [hRHS, hLHS, hscalar]
