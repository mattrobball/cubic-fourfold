module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
public import Mathlib.Data.Finsupp.Antidiagonal
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic.api
import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
The coefficients of a product in the bulk superpolynomial algebra.
-/

public section

namespace HodgeAtoms

open scoped TensorProduct

variable (d : {a : ℕ // 0 < a} → ℕ)

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPolyOf[" dd "]" =>
  (MvPolynomial {a : {n : ℕ // 0 < n} // Even (dd a)} ℂ ⊗[ℂ]
    ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (dd a)} →₀ ℂ))

/-- The Koszul exponent of a singleton against an indicator counts the smaller elements. -/
private theorem koszul_single_indicator (i : OddIdx[d]) (t : Finset OddIdx[d]) :
    TauCeti.koszulExponent (fun _ : OddIdx[d] => (1 : ZMod 2))
        (Finsupp.single i 1) (Finsupp.indicator t fun _ _ => 1) =
      (t.filter (fun j => j < i)).card := by
  have hsupp : (Finsupp.indicator t (fun _ _ => (1 : ℕ))).support ⊆ ↑t := by
    intro a ha
    rw [Finsupp.mem_support_iff] at ha
    by_contra hat
    exact ha (by simp [Finsupp.indicator, Finset.mem_coe] at hat ⊢; exact hat)
  have h0 : ∀ γ : OddIdx[d], (Finsupp.indicator t (fun _ _ => (1 : ℕ))).sum
      (fun η n => if η < γ ∧ (1 : ZMod 2) = 1 ∧ (1 : ZMod 2) = 1 then n * (0 : ℕ) else 0) = 0 := by
    intro γ
    rw [Finsupp.sum_of_support_subset _ hsupp _
      (fun η _ => by by_cases hηi : η < γ <;> simp [hηi])]
    apply Finset.sum_eq_zero
    intro η hη
    by_cases hηi : η < γ <;> simp [hηi, Finsupp.indicator_of_mem hη]
  rw [TauCeti.koszulExponent_apply, Finsupp.sum_single_index (h0 i),
    Finsupp.sum_of_support_subset _ hsupp _
      (fun η _ => by by_cases hηi : η < i <;> simp [hηi]), Finset.card_filter]
  apply Finset.sum_congr rfl
  intro η hη
  simp [Finsupp.indicator_of_mem hη]

/-- A unit of `ℤ` acts on a complex module as its complex cast. -/
private theorem units_smul_cast (u : ℤˣ) (x : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ)) :
    u • x = ((u : ℤ) : ℂ) • x :=
  (smul_left_cancel_iff u).mpr rfl

/-- Insertion into a finset does not depend on the decidable equality instance. -/
private theorem finset_insert_inst_congr {α : Type} (inst1 inst2 : DecidableEq α) (a : α)
    (s : Finset α) :
    @Insert.insert α (Finset α) (@Finset.instInsert α inst1) a s =
      @Insert.insert α (Finset α) (@Finset.instInsert α inst2) a s := by
  ext x
  simp only [Finset.mem_insert]

/-- The product of two exterior basis monomials at disjoint odd index sets is the odd
monomial sign times the basis monomial at the union. -/
private theorem extBasis_mul_of_disjoint {s t : Finset OddIdx[d]} (h : Disjoint s t) :
    (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra s *
      (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra t =
    ((oddMonomialSign d s t : ℤ) : ℂ) •
      (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra (s ∪ t) := by
  induction s using Finset.induction generalizing t with
  | empty =>
    have hind0 : Finsupp.indicator (∅ : Finset OddIdx[d]) (fun _ _ => (1 : ℕ)) = 0 := by
      ext a
      simp [Finsupp.indicator]
    simp [oddMonomialSign_def, hind0, ExteriorAlgebra.basis_apply]
  | insert i s hi ih =>
    have ht : Disjoint (insert i s) t := h
    have hi_t : i ∉ t := Finset.disjoint_left.mp ht (Finset.mem_insert_self i s)
    have hst : Disjoint s t := (Finset.disjoint_insert_left.mp ht).2
    set b := Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d]) with hb
    have hι : ExteriorAlgebra.ι ℂ (b i) * b.ExteriorAlgebra s =
        (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ) •
          b.ExteriorAlgebra (insert i s) := by
      rw [TauCeti.ExteriorAlgebra.ι_mul_basis, if_neg hi, units_smul_cast,
        finset_insert_inst_congr (fun a b => LinearOrder.toDecidableEq a b) inferInstance]
    have hsign2 : ExteriorAlgebra.ι ℂ (b i) * b.ExteriorAlgebra (s ∪ t) =
        (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i (s ∪ t)) : ℤˣ) : ℤ) : ℂ) •
          b.ExteriorAlgebra (insert i (s ∪ t)) := by
      have hnotmem : i ∉ s ∪ t := by simp [Finset.mem_union, hi, hi_t]
      rw [TauCeti.ExteriorAlgebra.ι_mul_basis, if_neg hnotmem, units_smul_cast,
        finset_insert_inst_congr (fun a b => LinearOrder.toDecidableEq a b) inferInstance]
    have hfilter_insert : ∀ (u : Finset OddIdx[d]),
        (insert i u).filter (fun j => j < i) = u.filter (fun j => j < i) := by
      intro u
      ext a
      by_cases ha : a = i
      · subst ha
        simp [hi]
      · simp [Finset.mem_filter, Finset.mem_insert, ha]
    have he1 : (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ) =
        (-1 : ℂ) ^ (s.filter (fun j => j < i)).card := by
      rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hfilter_insert]
      simp
    have he2 : (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i (s ∪ t)) : ℤˣ) : ℤ) : ℂ) =
        (-1 : ℂ) ^ ((s.filter (fun j => j < i)).card + (t.filter (fun j => j < i)).card) := by
      rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hfilter_insert]
      have hdisj : Disjoint (s.filter (fun j => j < i)) (t.filter (fun j => j < i)) :=
        Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
          (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hst)
      rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj, pow_add]
      simp [pow_add]
    have hsign_int : oddMonomialSign d (insert i s) t =
        (-1 : ℤ) ^ (t.filter (fun j => j < i)).card * oddMonomialSign d s t := by
      have hind : Finsupp.indicator (insert i s) (fun _ _ => (1 : ℕ)) =
          Finsupp.indicator s (fun _ _ => (1 : ℕ)) + Finsupp.single i 1 := by
        ext a
        by_cases ha : a = i
        · subst ha
          simp [Finsupp.indicator, hi]
        · by_cases has : a ∈ s <;> simp [Finsupp.indicator, ha, has]
      rw [oddMonomialSign_def d (insert i s) t, oddMonomialSign_def d s t, hind]
      simp only [map_add, AddMonoidHom.add_apply]
      rw [koszul_single_indicator, pow_add, mul_comm]
    have hscalar : (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ)⁻¹ *
          ((oddMonomialSign d s t : ℤ) : ℂ) *
          (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i (s ∪ t)) : ℤˣ) : ℤ) : ℂ) =
        ((oddMonomialSign d (insert i s) t : ℤ) : ℂ) := by
      have hsq : ((-1 : ℂ) ^ (s.filter (fun j => j < i)).card) *
          ((-1 : ℂ) ^ (s.filter (fun j => j < i)).card) = 1 := by
        rw [← pow_add]
        exact Even.neg_one_pow ⟨(s.filter (fun j => j < i)).card, rfl⟩
      have hinv : (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ)⁻¹ =
          (-1 : ℂ) ^ (s.filter (fun j => j < i)).card := by
        rw [he1, ← inv_pow]
        simp only [inv_neg, inv_one]
      rw [hinv, he2, hsign_int]
      push_cast
      rw [pow_add]
      have key : (-1 : ℂ) ^ (s.filter (fun j => j < i)).card *
            ((oddMonomialSign d s t : ℤ) : ℂ) *
            ((-1 : ℂ) ^ (s.filter (fun j => j < i)).card *
              (-1 : ℂ) ^ (t.filter (fun j => j < i)).card) =
          ((oddMonomialSign d s t : ℤ) : ℂ) * (-1 : ℂ) ^ (t.filter (fun j => j < i)).card *
            (((-1 : ℂ) ^ (s.filter (fun j => j < i)).card) *
              ((-1 : ℂ) ^ (s.filter (fun j => j < i)).card)) := by ring
      rw [key, hsq, mul_one]
      ring
    have hcne : (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ) ≠ 0 := by
      rw [he1]
      exact pow_ne_zero _ (by norm_num)
    have hB : b.ExteriorAlgebra (insert i s) =
        (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ)⁻¹ •
          (ExteriorAlgebra.ι ℂ (b i) * b.ExteriorAlgebra s) := by
      rw [hι, smul_smul, inv_mul_cancel₀ hcne, one_smul]
    calc b.ExteriorAlgebra (insert i s) * b.ExteriorAlgebra t
        = ((((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ)⁻¹ •
            (ExteriorAlgebra.ι ℂ (b i) * b.ExteriorAlgebra s)) * b.ExteriorAlgebra t := by
          rw [hB]
      _ = (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ)⁻¹ •
            (ExteriorAlgebra.ι ℂ (b i) * (b.ExteriorAlgebra s * b.ExteriorAlgebra t)) := by
          rw [smul_mul_assoc, mul_assoc]
      _ = (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ)⁻¹ •
            (ExteriorAlgebra.ι ℂ (b i) *
              (((oddMonomialSign d s t : ℤ) : ℂ) • b.ExteriorAlgebra (s ∪ t))) := by
          rw [ih hst]
      _ = ((((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ)⁻¹ *
            ((oddMonomialSign d s t : ℤ) : ℂ)) •
            (ExteriorAlgebra.ι ℂ (b i) * b.ExteriorAlgebra (s ∪ t)) := by
          rw [mul_smul_comm, smul_smul]
      _ = ((((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤˣ) : ℤ) : ℂ)⁻¹ *
            ((oddMonomialSign d s t : ℤ) : ℂ) *
            (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i (s ∪ t)) : ℤˣ) : ℤ) : ℂ)) •
            b.ExteriorAlgebra (insert i (s ∪ t)) := by
          rw [hsign2, smul_smul]
      _ = ((oddMonomialSign d (insert i s) t : ℤ) : ℂ) •
            b.ExteriorAlgebra ((insert i s) ∪ t) := by
          rw [hscalar]
          have hunion : insert i (s ∪ t) = (insert i s) ∪ t := by
            ext a
            simp only [Finset.mem_insert, Finset.mem_union, or_assoc]
          rw [hunion]

set_option quotPrecheck false

local notation "BulkBasis[" dd "]" =>
  (Module.Basis.tensorProduct (MvPolynomial.basisMonomials EvenIdx[dd] ℂ)
    (Module.Basis.ExteriorAlgebra (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[dd]))))

/-- On basis monomials, the coordinate of a product is the odd monomial sign when the even
exponents add up and the odd index sets are disjoint with union the target index set, and
zero otherwise. -/
private theorem bulkBasis_repr_mul_basis (i j mb : BulkIndex[d]) :
    BulkBasis[d].repr (BulkBasis[d] i * BulkBasis[d] j) mb =
      if (i.1 + j.1 = mb.1 ∧ Disjoint i.2 j.2 ∧ i.2 ∪ j.2 = mb.2) then
        ((oddMonomialSign d i.2 j.2 : ℤ) : ℂ) else 0 := by
  obtain ⟨i1, i2⟩ := i
  obtain ⟨j1, j2⟩ := j
  obtain ⟨m1, m2⟩ := mb
  letI : Ring (BulkPolyOf[d]) := Algebra.TensorProduct.instRing
  letI : Algebra ℂ (BulkPolyOf[d]) := Algebra.TensorProduct.instAlgebra
  have hB : ∀ (p : EvenIdx[d] →₀ ℕ) (s : Finset OddIdx[d]),
      BulkBasis[d] (p, s) =
        (MvPolynomial.monomial p 1) ⊗ₜ[ℂ]
          ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra s) := by
    intro p s
    rw [Module.Basis.tensorProduct_apply,
      show (MvPolynomial.basisMonomials EvenIdx[d] ℂ) p = MvPolynomial.monomial p 1 from
        congrFun (MvPolynomial.coe_basisMonomials EvenIdx[d] ℂ) p]
  by_cases hdisj : Disjoint i2 j2
  · have hmul : BulkBasis[d] (i1, i2) * BulkBasis[d] (j1, j2) =
        ((oddMonomialSign d i2 j2 : ℤ) : ℂ) • BulkBasis[d] (i1 + j1, i2 ∪ j2) := by
      rw [hB, hB, Algebra.TensorProduct.tmul_mul_tmul, MvPolynomial.monomial_mul_monomial,
        extBasis_mul_of_disjoint (d := d) hdisj, TensorProduct.tmul_smul, mul_one, ← hB]
    rw [hmul]
    by_cases hcond : (i1 + j1 = m1 ∧ Disjoint i2 j2 ∧ i2 ∪ j2 = m2)
    · rw [if_pos hcond]
      obtain ⟨h1, -, h2⟩ := hcond
      have hmk : BulkBasis[d].repr (BulkBasis[d] (i1 + j1, i2 ∪ j2)) (m1, m2) = 1 := by
        rw [Module.Basis.repr_self, Finsupp.single_apply, if_pos (Prod.ext h1 h2)]
      rw [map_smul, Finsupp.smul_apply, hmk, smul_eq_mul, mul_one]
    · rw [if_neg hcond]
      have hmk : BulkBasis[d].repr (BulkBasis[d] (i1 + j1, i2 ∪ j2)) (m1, m2) = 0 := by
        rw [Module.Basis.repr_self, Finsupp.single_apply, if_neg]
        intro hkk
        exact hcond ⟨congrArg Prod.fst hkk, hdisj, congrArg Prod.snd hkk⟩
      rw [map_smul, Finsupp.smul_apply, hmk, smul_eq_mul, mul_zero]
  · have h0 : (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra i2 *
        (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra j2 = 0 := by
      have h := ExteriorAlgebra.basis_mul_of_not_disjoint
        (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d]))
        (s := ⟨i2, rfl⟩) (t := ⟨j2, rfl⟩)
        (by simpa using hdisj)
      simpa using h
    rw [hB, hB, Algebra.TensorProduct.tmul_mul_tmul, h0, TensorProduct.tmul_zero, map_zero,
      if_neg (fun hc => hdisj hc.2.1), Finsupp.zero_apply]

open scoped Classical in
/-- The coordinate of a product in the bulk polynomial algebra is the convolution over even
exponent decompositions and odd subsets, weighted by the odd monomial sign. -/
theorem bulkBasis_repr_mul (b1 b2 : BulkPolyOf[d]) (mb : BulkIndex[d]) :
    BulkBasis[d].repr (b1 * b2) mb =
      ∑ p ∈ Finset.antidiagonal mb.1, ∑ s ∈ mb.2.powerset,
        ((oddMonomialSign d s (mb.2 \ s) : ℤ) : ℂ) *
          (BulkBasis[d].repr b1 (p.1, s) * BulkBasis[d].repr b2 (p.2, mb.2 \ s)) := by
  obtain ⟨m1, m2⟩ := mb
  letI : Ring (BulkPolyOf[d]) := Algebra.TensorProduct.instRing
  letI : Algebra ℂ (BulkPolyOf[d]) := Algebra.TensorProduct.instAlgebra
  have hb1 : b1 = ∑ i ∈ (BulkBasis[d].repr b1).support, BulkBasis[d].repr b1 i • BulkBasis[d] i := by
    conv_lhs => rw [← BulkBasis[d].repr.symm_apply_apply b1]
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
    rfl
  have hb2 : b2 = ∑ i ∈ (BulkBasis[d].repr b2).support, BulkBasis[d].repr b2 i • BulkBasis[d] i := by
    conv_lhs => rw [← BulkBasis[d].repr.symm_apply_apply b2]
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
    rfl
  have hprod : b1 * b2 =
      ∑ i ∈ (BulkBasis[d].repr b1).support, ∑ j ∈ (BulkBasis[d].repr b2).support,
        (BulkBasis[d].repr b1 i * BulkBasis[d].repr b2 j) • (BulkBasis[d] i * BulkBasis[d] j) := by
    conv_lhs => rw [hb1, hb2]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_mul_smul_comm]
  have hLHS : BulkBasis[d].repr (b1 * b2) (m1, m2) =
      ∑ i ∈ (BulkBasis[d].repr b1).support, ∑ j ∈ (BulkBasis[d].repr b2).support,
        (BulkBasis[d].repr b1 i * BulkBasis[d].repr b2 j) *
          BulkBasis[d].repr (BulkBasis[d] i * BulkBasis[d] j) (m1, m2) := by
    rw [hprod]
    simp [map_sum, map_smul, smul_eq_mul]
  set F : BulkIndex[d] × BulkIndex[d] → ℂ := fun ij =>
    if (ij.1.1 + ij.2.1 = m1 ∧ Disjoint ij.1.2 ij.2.2 ∧ ij.1.2 ∪ ij.2.2 = m2) then
      ((oddMonomialSign d ij.1.2 ij.2.2 : ℤ) : ℂ) *
        (BulkBasis[d].repr b1 ij.1 * BulkBasis[d].repr b2 ij.2)
    else 0 with hF
  have hFne : ∀ ij : BulkIndex[d] × BulkIndex[d], F ij ≠ 0 →
      ij.1.1 + ij.2.1 = m1 ∧ Disjoint ij.1.2 ij.2.2 ∧ ij.1.2 ∪ ij.2.2 = m2 := by
    intro ij hij
    by_contra hc
    exact hij (by simp [hF, hc])
  have hsupp1 : Function.support F ⊆
      ↑((BulkBasis[d].repr b1).support ×ˢ (BulkBasis[d].repr b2).support) := by
    intro ij hij
    rw [Function.mem_support] at hij
    have h1 : BulkBasis[d].repr b1 ij.1 ≠ 0 := by
      intro h0
      exact hij (by simp [hF, hFne ij hij, h0])
    have h2 : BulkBasis[d].repr b2 ij.2 ≠ 0 := by
      intro h0
      exact hij (by simp [hF, hFne ij hij, h0])
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finsupp.mem_support_iff.mpr h1, Finsupp.mem_support_iff.mpr h2⟩)
  have hsupp2 : Function.support F ⊆
      ↑(((Finset.antidiagonal m1) ×ˢ (m2.powerset)).image
        (fun ps : ((EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) × Finset OddIdx[d] =>
          ((ps.1.1, ps.2), (ps.1.2, m2 \ ps.2)))) := by
    intro ij hij
    rw [Function.mem_support] at hij
    obtain ⟨hc1, hc2, hc3⟩ := hFne ij hij
    have hsub : ij.1.2 ⊆ m2 := hc3 ▸ Finset.subset_union_left
    have hsdiff : ij.2.2 = m2 \ ij.1.2 := by
      ext a
      simp only [Finset.mem_sdiff]
      constructor
      · intro ha
        refine ⟨?_, fun ha1 => Finset.disjoint_left.mp hc2 ha1 ha⟩
        rw [← hc3]
        exact Finset.mem_union.mpr (Or.inr ha)
      · intro ha
        obtain ⟨ha2, ha1⟩ := ha
        rw [← hc3] at ha2
        rcases Finset.mem_union.mp ha2 with h | h
        · exact absurd h ha1
        · exact h
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨((ij.1.1, ij.2.1), ij.1.2), Finset.mem_product.mpr
      ⟨Finset.mem_antidiagonal.mpr hc1, Finset.mem_powerset.mpr hsub⟩,
      by simp [Prod.ext_iff, hsdiff]⟩
  calc BulkBasis[d].repr (b1 * b2) (m1, m2)
      = ∑ i ∈ (BulkBasis[d].repr b1).support, ∑ j ∈ (BulkBasis[d].repr b2).support, F (i, j) := by
        rw [hLHS]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [bulkBasis_repr_mul_basis]
        simp only [hF]
        by_cases hc : (i.1 + j.1 = m1 ∧ Disjoint i.2 j.2 ∧ i.2 ∪ j.2 = m2)
        · rw [if_pos hc, if_pos hc]
          ring
        · rw [if_neg hc, if_neg hc, mul_zero]
    _ = ∑ ij ∈ (BulkBasis[d].repr b1).support ×ˢ (BulkBasis[d].repr b2).support, F ij :=
        (Finset.sum_product _ _ _).symm
    _ = ∑ᶠ ij, F ij := (finsum_eq_sum_of_support_subset F hsupp1).symm
    _ = ∑ ij ∈ ((Finset.antidiagonal m1) ×ˢ (m2.powerset)).image
          (fun ps : ((EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) × Finset OddIdx[d] =>
            ((ps.1.1, ps.2), (ps.1.2, m2 \ ps.2))), F ij :=
        finsum_eq_sum_of_support_subset F hsupp2
    _ = ∑ ps ∈ (Finset.antidiagonal m1) ×ˢ (m2.powerset),
          F ((ps.1.1, ps.2), (ps.1.2, m2 \ ps.2)) := by
        rw [Finset.sum_image]
        intro x _ y _ hxy
        simp only [Prod.mk.injEq] at hxy
        obtain ⟨⟨h1, h2⟩, h3, -⟩ := hxy
        exact Prod.ext (Prod.ext h1 h3) h2
    _ = ∑ p ∈ Finset.antidiagonal m1, ∑ s ∈ m2.powerset, F ((p.1, s), (p.2, m2 \ s)) :=
        Finset.sum_product _ _ _
    _ = ∑ p ∈ Finset.antidiagonal m1, ∑ s ∈ m2.powerset,
          ((oddMonomialSign d s (m2 \ s) : ℤ) : ℂ) *
            (BulkBasis[d].repr b1 (p.1, s) * BulkBasis[d].repr b2 (p.2, m2 \ s)) := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro s hs
        have hpmem : p.1 + p.2 = m1 := Finset.mem_antidiagonal.mp hp
        have hsmem : s ⊆ m2 := Finset.mem_powerset.mp hs
        have hunion : s ∪ (m2 \ s) = m2 := by
          ext a
          constructor
          · intro ha
            rcases Finset.mem_union.mp ha with h | h
            · exact hsmem h
            · exact (Finset.mem_sdiff.mp h).1
          · intro ha
            by_cases has : a ∈ s
            · exact Finset.mem_union.mpr (Or.inl has)
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨ha, has⟩))
        have hc : (p.1 + p.2 = m1 ∧ Disjoint s (m2 \ s) ∧ s ∪ (m2 \ s) = m2) := by
          refine ⟨hpmem, ?_, hunion⟩
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          exact (Finset.mem_sdiff.mp ha2).2 ha1
        simp only [hF]
        rw [if_pos hc]

end HodgeAtoms
