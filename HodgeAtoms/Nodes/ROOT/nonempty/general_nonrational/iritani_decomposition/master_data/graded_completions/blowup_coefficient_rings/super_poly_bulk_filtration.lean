module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.bulk_basis_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration_public.bulkCoordinateIdealFiltration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.homogeneousComponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

private theorem superPoly_surv_finite (d : {a : ℕ // 0 < a} → ℕ) (n : ℕ) :
    let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
    let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
    ({mb : (E →₀ ℕ) × Finset O |
      (∀ a : E, (a.1.1 ≤ n + 1 → mb.1 a < n + 1) ∧ (n + 1 < a.1.1 → mb.1 a = 0)) ∧
      (∀ a ∈ mb.2, a.1.1 ≤ n + 1 ∧ 0 < n)}).Finite := by
  classical
  intro E O
  let enc : ((E →₀ ℕ) × Finset O) → (Fin (n + 2) → Fin (n + 1)) × Finset (Fin (n + 2)) :=
    fun mb =>
      (fun i => if h : ∃ h0 : 0 < i.1, Even (d ⟨i.1, h0⟩) then
          if hlt : mb.1 ⟨⟨i.1, h.1⟩, h.2⟩ < n + 1 then ⟨mb.1 ⟨⟨i.1, h.1⟩, h.2⟩, hlt⟩ else 0
        else 0,
       Finset.univ.filter fun i : Fin (n + 2) =>
         ∃ (h0 : 0 < i.1) (ho : Odd (d ⟨i.1, h0⟩)), (⟨⟨i.1, h0⟩, ho⟩ : O) ∈ mb.2)
  have hinj : Set.InjOn enc {mb : (E →₀ ℕ) × Finset O |
      (∀ a : E, (a.1.1 ≤ n + 1 → mb.1 a < n + 1) ∧ (n + 1 < a.1.1 → mb.1 a = 0)) ∧
      (∀ a ∈ mb.2, a.1.1 ≤ n + 1 ∧ 0 < n)} := by
    intro x hx y hy hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    apply Prod.ext
    · ext a
      by_cases hle : a.1.1 ≤ n + 1
      · let i : Fin (n + 2) := ⟨a.1.1, Nat.lt_succ_of_le hle⟩
        have hi := congrFun h1 i
        have hex : ∃ h0 : 0 < i.1, Even (d ⟨i.1, h0⟩) := ⟨a.1.2, a.2⟩
        have hxlt : x.1 a < n + 1 := (hx.1 a).1 hle
        have hylt : y.1 a < n + 1 := (hy.1 a).1 hle
        simp only [enc, i, hex, ↓reduceDIte] at hi
        change (if h : x.1 a < n + 1 then ⟨x.1 a, h⟩ else (0 : Fin (n + 1))) =
          (if h : y.1 a < n + 1 then ⟨y.1 a, h⟩ else (0 : Fin (n + 1))) at hi
        simp only [hxlt, hylt, ↓reduceDIte] at hi
        exact congrArg Fin.val hi
      · have hgt : n + 1 < a.1.1 := Nat.lt_of_not_ge hle
        rw [(hx.1 a).2 hgt, (hy.1 a).2 hgt]
    · ext a
      constructor <;> intro ha
      · have hle : a.1.1 ≤ n + 1 := (hx.2 a ha).1
        let i : Fin (n + 2) := ⟨a.1.1, Nat.lt_succ_of_le hle⟩
        have hi : i ∈ (enc x).2 := by
          simp only [enc, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨a.1.2, a.2, ha⟩
        rw [h2] at hi
        simp only [enc, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hi with ⟨_, _, hy'⟩
        exact hy'
      · have hle : a.1.1 ≤ n + 1 := (hy.2 a ha).1
        let i : Fin (n + 2) := ⟨a.1.1, Nat.lt_succ_of_le hle⟩
        have hi : i ∈ (enc y).2 := by
          simp only [enc, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨a.1.2, a.2, ha⟩
        rw [← h2] at hi
        simp only [enc, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hi with ⟨_, _, hx'⟩
        exact hx'
  exact Set.Finite.of_finite_image (Set.toFinite _) hinj

private theorem superPoly_mul_disjoint (R : Type*) [CommRing R] (d : {a : ℕ // 0 < a} → ℕ) :
    let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
    let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
    let B : Module.Basis ((E →₀ ℕ) × Finset O) R
        (TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))) :=
      (MvPolynomial.basisMonomials E R).tensorProduct
        (Finsupp.basisSingleOne (R := R) (ι := O)).ExteriorAlgebra
    ∀ m n : (E →₀ ℕ) × Finset O, Disjoint m.2 n.2 →
      ∃ c : ℤˣ, B m * B n = c • B (m.1 + n.1, m.2 ∪ n.2) := bulkBasisMulDisjoint R d

private theorem superPoly_mul_nondisjoint (R : Type*) [CommRing R] (d : {a : ℕ // 0 < a} → ℕ) :
    let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
    let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
    let B : Module.Basis ((E →₀ ℕ) × Finset O) R
        (TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))) :=
      (MvPolynomial.basisMonomials E R).tensorProduct
        (Finsupp.basisSingleOne (R := R) (ι := O)).ExteriorAlgebra
    ∀ m n : (E →₀ ℕ) × Finset O, ¬Disjoint m.2 n.2 → B m * B n = 0 := bulkBasisMulNondisjoint R d
private theorem superPoly_jb_iff (R : Type*) [CommRing R] (d : {a : ℕ // 0 < a} → ℕ) (n : ℕ)
    (bGen : ℕ+ → TensorProduct R (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R)
      (ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)))
    (hbGen_even : ∀ (a : ℕ+) (h : Even (d a)),
      bGen a = ((MvPolynomial.basisMonomials {a : {n : ℕ // 0 < n} // Even (d a)} R).tensorProduct
        (Finsupp.basisSingleOne (R := R) (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra)
        (Finsupp.single ⟨a, h⟩ 1, ∅))
    (hbGen_odd : ∀ (a : ℕ+) (ho : Odd (d a)),
      bGen a = ((MvPolynomial.basisMonomials {a : {n : ℕ // 0 < n} // Even (d a)} R).tensorProduct
        (Finsupp.basisSingleOne (R := R) (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra)
        (0, {⟨a, ho⟩}))
    (x : TensorProduct R (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R)
      (ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)))
    (grading : ℤ × ZMod 2 → Submodule R
      (TensorProduct R (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R)
        (ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))))
    [GradedRing grading]
    [SupercommutativeAlgebra
      (TensorProduct R (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R)
        (ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))) grading]
    (hbGen_homogeneous : ∀ a, SetLike.IsHomogeneousElem grading (bGen a)) :
    let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
    let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
    let B : Module.Basis ((E →₀ ℕ) × Finset O) R
        (TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))) :=
      (MvPolynomial.basisMonomials E R).tensorProduct
        (Finsupp.basisSingleOne (R := R) (ι := O)).ExteriorAlgebra
    let Surv : Set ((E →₀ ℕ) × Finset O) :=
      {mb | (∀ a : E, (a.1.1 ≤ n + 1 → mb.1 a < n + 1) ∧ (n + 1 < a.1.1 → mb.1 a = 0)) ∧
            (∀ a ∈ mb.2, a.1.1 ≤ n + 1 ∧ 0 < n)}
    x ∈ ((bulkCoordinateIdealFiltration grading bGen hbGen_homogeneous).val
      ⟨n + 1, Nat.zero_lt_succ n⟩).val ↔
      ∀ mb ∈ Surv, B.repr x mb = 0 := by
  classical
  intro E O B Surv
  let SuperPoly := TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))
  let J : Ideal SuperPoly := ((bulkCoordinateIdealFiltration grading bGen hbGen_homogeneous).val
    ⟨n + 1, Nat.zero_lt_succ n⟩).val
  have hJ_eq : J = Ideal.span {y | (∃ i : {a : ℕ+ // a ≤ ⟨n + 1, Nat.zero_lt_succ n⟩},
      bGen i.1 ^ (n + 1) = y) ∨
    ∃ a : {a : ℕ+ // ⟨n + 1, Nat.zero_lt_succ n⟩ < a}, bGen a.1 = y} := by
    rfl
  have hB1 : B (0, ∅) = 1 := by
    simp [B, MvPolynomial.coe_basisMonomials, ExteriorAlgebra.basis_apply,
      ExteriorAlgebra.ιMulti_family, Algebra.TensorProduct.one_def]
    congr 1
  have hExtEmpty : (Finsupp.basisSingleOne (R := R) (ι := O)).ExteriorAlgebra ∅ = 1 := by
    simp only [ExteriorAlgebra.basis_apply, ExteriorAlgebra.ιMulti_family, Finset.card_empty]
    exact ExteriorAlgebra.ιMulti_zero_apply _
  have hbGen_even_pow : ∀ (a : ℕ+) (h : Even (d a)) (k : ℕ),
      bGen a ^ k = B (Finsupp.single ⟨a, h⟩ k, ∅) := by
    intro a h k
    induction k with
    | zero => simpa using hB1.symm
    | succ k ih =>
      rw [pow_succ, ih, hbGen_even a h]
      simp only [B, Module.Basis.tensorProduct_apply', Algebra.TensorProduct.tmul_mul_tmul,
        MvPolynomial.coe_basisMonomials, hExtEmpty, mul_one]
      rw [MvPolynomial.monomial_mul_monomial, one_mul, Finsupp.single_add]
  have hbGen_odd_sq : ∀ (a : ℕ+) (ho : Odd (d a)), bGen a * bGen a = 0 := by
    intro a ho
    rw [hbGen_odd a ho]
    simp only [Module.Basis.tensorProduct_apply', Algebra.TensorProduct.tmul_mul_tmul]
    let s : Set.powersetCard O 1 := ⟨{⟨a, ho⟩}, Finset.card_singleton _⟩
    rw [ExteriorAlgebra.basis_mul_of_not_disjoint (Finsupp.basisSingleOne (R := R)) s s
      (fun hd => Finset.singleton_ne_empty (⟨a, ho⟩ : O) (disjoint_self.mp hd))]
    simp only [TensorProduct.tmul_zero]
  have hsum_repr : ∀ z : SuperPoly, z = ∑ m ∈ (B.repr z).support, (B.repr z m) • B m := by
    intro z
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (B.linearCombination_repr z).symm
  constructor
  · intro hx
    change x ∈ J at hx
    rw [hJ_eq] at hx
    let V : Ideal SuperPoly :=
      { carrier := {y : SuperPoly | ∀ mb ∈ Surv, B.repr y mb = 0}
        add_mem' := fun {y₁ y₂} h₁ h₂ mb hmb => by rw [map_add, Finsupp.add_apply, h₁ mb hmb, h₂ mb hmb, add_zero]
        zero_mem' := fun mb _ => by simp
        smul_mem' := fun a y hy mb hmb => by
          change (Finsupp.applyAddHom mb) (B.repr (a * y)) = 0
          conv_lhs => rw [hsum_repr a, hsum_repr y]
          rw [Finset.sum_mul, map_sum, map_sum]
          apply Finset.sum_eq_zero
          intro m₁ _
          rw [Finset.mul_sum, map_sum, map_sum]
          apply Finset.sum_eq_zero
          intro m₂ hm₂
          rw [smul_mul_assoc, mul_smul_comm, Finsupp.applyAddHom_apply, map_smul, map_smul,
            Finsupp.smul_apply, Finsupp.smul_apply]
          change (B.repr a m₁) • ((B.repr y m₂) • (B.repr (B m₁ * B m₂) mb)) = 0
          have hm₂_not : m₂ ∉ Surv := fun hsurv =>
            (Finsupp.mem_support_iff.mp hm₂) (hy m₂ hsurv)
          by_cases hd : Disjoint m₁.2 m₂.2
          · obtain ⟨c, hc⟩ := superPoly_mul_disjoint R d m₁ m₂ hd
            rw [hc, Units.smul_def, map_zsmul]
            change (B.repr a m₁) • ((B.repr y m₂) • (((c : ℤ) • B.repr (B (m₁.1 + m₂.1, m₁.2 ∪ m₂.2))) mb)) = 0
            rw [B.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
            have hne : (m₁.1 + m₂.1, m₁.2 ∪ m₂.2) ≠ mb := by
              intro heq
              apply hm₂_not
              constructor
              · intro a
                have ha := hmb.1 a
                have hval : m₁.1 a + m₂.1 a = mb.1 a := by
                  simpa [Finsupp.add_apply] using congrArg (fun p : (E →₀ ℕ) × Finset O => p.1 a) heq
                exact ⟨fun hle => lt_of_le_of_lt (Nat.le_add_left _ _) (hval ▸ ha.1 hle),
                  fun hgt => Nat.eq_zero_of_add_eq_zero_left (hval.trans (ha.2 hgt))⟩
              · intro a ha
                have ha' : a ∈ mb.2 := by
                  have h2 := congrArg Prod.snd heq
                  exact h2 ▸ Finset.mem_union_right _ ha
                exact hmb.2 a ha'
            rw [ite_eq_right hne, smul_zero, smul_zero, smul_zero]
          · rw [superPoly_mul_nondisjoint R d m₁ m₂ hd, map_zero, Finsupp.zero_apply, smul_zero, smul_zero] }
    have hle : J ≤ V := by
      change Ideal.span _ ≤ V
      rw [Ideal.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨a, rfl⟩)
      · intro mb hmb
        by_cases hev : Even (d i.1)
        · change (B.repr (bGen i.1 ^ (n + 1))) mb = 0
          rw [hbGen_even_pow i.1 hev (n + 1), B.repr_self, Finsupp.single_apply, ite_eq_right]
          intro heq
          have hval : n + 1 = mb.1 ⟨i.1, hev⟩ := by
            simpa using congrArg (fun p : (E →₀ ℕ) × Finset O => p.1 ⟨i.1, hev⟩) heq
          have hlt := (hmb.1 ⟨i.1, hev⟩).1 i.2
          omega
        · have ho : Odd (d i.1) := Nat.not_even_iff_odd.mp hev
          cases n with
          | zero =>
            change (B.repr (bGen i.1 ^ 1)) mb = 0
            rw [pow_one, hbGen_odd i.1 ho, B.repr_self, Finsupp.single_apply, ite_eq_right]
            intro heq
            have hmem : (⟨i.1, ho⟩ : O) ∈ mb.2 := by
              have h2 := congrArg Prod.snd heq
              exact h2 ▸ Finset.mem_singleton_self _
            exact Nat.lt_irrefl 0 (hmb.2 ⟨i.1, ho⟩ hmem).2
          | succ k =>
            change (B.repr (bGen i.1 ^ (k + 2))) mb = 0
            have hz : bGen i.1 ^ (k + 2) = 0 := by
              rw [pow_succ, pow_succ, mul_assoc, hbGen_odd_sq i.1 ho, mul_zero]
            rw [hz, map_zero, Finsupp.zero_apply]
      · intro mb hmb
        by_cases hev : Even (d a.1)
        · rw [hbGen_even a.1 hev, B.repr_self, Finsupp.single_apply, ite_eq_right]
          intro heq
          have hval : 1 = mb.1 ⟨a.1, hev⟩ := by
            simpa using congrArg (fun p : (E →₀ ℕ) × Finset O => p.1 ⟨a.1, hev⟩) heq
          exact one_ne_zero (hval.trans ((hmb.1 ⟨a.1, hev⟩).2 a.2))
        · have ho : Odd (d a.1) := Nat.not_even_iff_odd.mp hev
          rw [hbGen_odd a.1 ho, B.repr_self, Finsupp.single_apply, ite_eq_right]
          intro heq
          have hmem : (⟨a.1, ho⟩ : O) ∈ mb.2 := by
            have h2 := congrArg Prod.snd heq
            exact h2 ▸ Finset.mem_singleton_self _
          exact Nat.not_lt_of_ge (hmb.2 ⟨a.1, ho⟩ hmem).1 a.2
    exact hle hx
  · intro hzero
    rw [hsum_repr x]
    refine J.sum_mem fun mb hmb_supp => ?_
    have hmb_not : mb ∉ Surv := fun hsurv => (Finsupp.mem_support_iff.mp hmb_supp) (hzero mb hsurv)
    have hB_mem : B mb ∈ J := by
      have hgen_le : ∀ (i : ℕ+), i ≤ ⟨n + 1, Nat.zero_lt_succ n⟩ → bGen i ^ (n + 1) ∈ J :=
        fun i hi => Ideal.subset_span (Or.inl ⟨⟨i, hi⟩, rfl⟩)
      have hgen_gt : ∀ (a : ℕ+), ⟨n + 1, Nat.zero_lt_succ n⟩ < a → bGen a ∈ J :=
        fun a ha => Ideal.subset_span (Or.inr ⟨⟨a, ha⟩, rfl⟩)
      by_cases hE : ∀ a : E, (a.1.1 ≤ n + 1 → mb.1 a < n + 1) ∧ (n + 1 < a.1.1 → mb.1 a = 0)
      · have hO : ¬∀ a ∈ mb.2, a.1.1 ≤ n + 1 ∧ 0 < n := fun hO => hmb_not ⟨hE, hO⟩
        push Not at hO
        obtain ⟨a, ha_mem, ha_bad⟩ := hO
        have hdisj : Disjoint (mb.2.erase a) {a} := Finset.disjoint_singleton_right.mpr (Finset.notMem_erase a mb.2)
        obtain ⟨c, hc⟩ := superPoly_mul_disjoint R d (mb.1, mb.2.erase a) (0, {a}) hdisj
        have heq_mb : (mb.1 + 0, mb.2.erase a ∪ {a}) = mb := by
          apply Prod.ext
          · exact add_zero mb.1
          · rw [Finset.union_comm, Finset.singleton_union, Finset.insert_erase ha_mem]
        rw [heq_mb] at hc
        have hB_eq : B mb = c⁻¹ • (B (mb.1, mb.2.erase a) * bGen a.1) := by
          rw [hbGen_odd a.1 a.2, hc, inv_smul_smul]
        rw [hB_eq]
        apply (J.restrictScalars R).smul_of_tower_mem c⁻¹
        apply J.mul_mem_left
        by_cases hle : a.1.1 ≤ n + 1
        · have hn0 : n = 0 := Nat.eq_zero_of_le_zero (ha_bad hle)
          subst hn0
          simpa only [zero_add, pow_one] using hgen_le a.1 hle
        · exact hgen_gt a.1 (Nat.lt_of_not_ge hle)
      · push Not at hE
        obtain ⟨a, ha_bad⟩ := hE
        by_cases hle : a.1.1 ≤ n + 1
        · have hge : n + 1 ≤ mb.1 a := by
            by_contra hlt
            have := (ha_bad (fun _ => Nat.lt_of_not_ge hlt)).1
            omega
          have hadd : (mb.1 - Finsupp.single a (n + 1)) + Finsupp.single a (n + 1) = mb.1 := by
            ext b
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with hab
            · subst hab; omega
            · omega
          have hmul_eq : B (mb.1 - Finsupp.single a (n + 1), mb.2) * B (Finsupp.single a (n + 1), ∅) = B mb := by
            simp only [B, Module.Basis.tensorProduct_apply', Algebra.TensorProduct.tmul_mul_tmul,
              MvPolynomial.coe_basisMonomials, hExtEmpty, mul_one]
            rw [MvPolynomial.monomial_mul_monomial, one_mul, hadd]
          rw [← hmul_eq, ← hbGen_even_pow a.1 a.2 (n + 1)]
          exact J.mul_mem_left _ (hgen_le a.1 hle)
        · have hgt : n + 1 < a.1.1 := Nat.lt_of_not_ge hle
          have hne : mb.1 a ≠ 0 := (ha_bad (fun h => by omega)).2
          have hge : 1 ≤ mb.1 a := Nat.pos_of_ne_zero hne
          have hadd : (mb.1 - Finsupp.single a 1) + Finsupp.single a 1 = mb.1 := by
            ext b
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with hab
            · subst hab; omega
            · omega
          have hmul_eq : B (mb.1 - Finsupp.single a 1, mb.2) * B (Finsupp.single a 1, ∅) = B mb := by
            simp only [B, Module.Basis.tensorProduct_apply', Algebra.TensorProduct.tmul_mul_tmul,
              MvPolynomial.coe_basisMonomials, hExtEmpty, mul_one]
            rw [MvPolynomial.monomial_mul_monomial, one_mul, hadd]
          rw [← hmul_eq, ← hbGen_even a.1 a.2]
          exact J.mul_mem_left _ (hgen_gt a.1 hgt)
    exact (J.restrictScalars R).smul_mem _ hB_mem

/-- Packages the integer grading `G_B`, descending homogeneous two-sided bulk ideal filtration
`J_B n = J_{n+1}`, and finite surviving-monomial criterion on the countable bulk superpolynomial
algebra over a commutative ring `R`. At level `n`, surviving even exponents are below `n + 1` through index `n + 1`
and zero above it; surviving odd indices are at most `n + 1`, and are absent when `n = 0`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.super_poly_bulk_filtration"]
noncomputable def superPolyBulkFiltration (R : Type*) [CommRing R] (d : {a : ℕ // 0 < a} → ℕ) :
    let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
    let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
    let SuperPoly := TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))
    let B : Module.Basis ((E →₀ ℕ) × Finset O) R SuperPoly :=
      (MvPolynomial.basisMonomials E R).tensorProduct
        (Finsupp.basisSingleOne (R := R) (ι := O)).ExteriorAlgebra
    let GB : ℤ → Submodule R SuperPoly :=
      fun w => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p)
    let Surv (n : ℕ) : Set ((E →₀ ℕ) × Finset O) :=
      {mb | (∀ a : E, (a.1.1 ≤ n + 1 → mb.1 a < n + 1) ∧ (n + 1 < a.1.1 → mb.1 a = 0)) ∧
            (∀ a ∈ mb.2, a.1.1 ≤ n + 1 ∧ 0 < n)}
    { JB : ℕ → Ideal SuperPoly //
      DirectSum.IsInternal GB ∧
      (1 : SuperPoly) ∈ GB 0 ∧
      (∀ u v (x : GB u) (y : GB v), (x : SuperPoly) * y ∈ GB (u + v)) ∧
      (∀ n, JB (n + 1) ≤ JB n) ∧
      (∀ n, (JB n).IsTwoSided) ∧
      (∀ (hInt : DirectSum.IsInternal GB) n (x : SuperPoly), x ∈ JB n → ∀ w,
        (((DirectSum.component R ℤ (fun w => ↥(GB w)) w)
          ((LinearEquiv.ofBijective (DirectSum.coeLinearMap GB) hInt).symm x) : GB w) :
            SuperPoly) ∈ JB n) ∧
      (∀ n, (Surv n).Finite) ∧
      (∀ n (x : SuperPoly), x ∈ JB n ↔ ∀ mb ∈ Surv n, B.repr x mb = 0) } := by
  classical
  intro E O SuperPoly B GB Surv
  let B' : Module.Basis ((E →₀ ℕ) × Finset O) R
      (TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))) := B
  let H := CountableSuperPolynomialAlgebra.homogeneousComponent R d
  let degB := CountableSuperPolynomialAlgebra.monomialBidegree d
  have hH_eq : ∀ w, H w = Submodule.span R (B' '' {m | degB m = w}) := fun _ => rfl
  have partitionB : ∀ {Γ : Type} [DecidableEq Γ] (weight : (E →₀ ℕ) × Finset O → Γ),
      DirectSum.IsInternal (fun w => Submodule.span R (B' '' {i | weight i = w})) := by
    intro Γ _ weight
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · intro w
      have hd : Disjoint {i | weight i = w} {i | weight i ≠ w} :=
        Set.disjoint_left.mpr fun i hi hn => hn hi
      apply (B'.linearIndependent.disjoint_span_image hd).mono_right
      refine iSup_le fun v => iSup_le fun hv => ?_
      apply Submodule.span_mono
      apply Set.image_mono
      intro i hi
      change weight i ≠ w
      change weight i = v at hi
      exact hi ▸ hv
    · apply le_antisymm le_top
      rw [← B'.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (le_iSup (fun w => Submodule.span R (B' '' {i | weight i = w}))
        (weight i)) (Submodule.subset_span ⟨i, rfl, rfl⟩)
  have hIntH : DirectSum.IsInternal H := partitionB degB
  have hB1 : B' (0, ∅) = 1 := by
    simp [B', B, MvPolynomial.coe_basisMonomials, ExteriorAlgebra.basis_apply,
      ExteriorAlgebra.ιMulti_family, Algebra.TensorProduct.one_def]
    congr 1
  have honeH : (1 : TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))) ∈ H (0, 0) := by
    rw [← hB1]
    exact Submodule.subset_span ⟨(0, ∅), by simp [CountableSuperPolynomialAlgebra.monomialBidegree], rfl⟩
  have deg_add : ∀ m n : (E →₀ ℕ) × Finset O, Disjoint m.2 n.2 →
      degB (m.1 + n.1, m.2 ∪ n.2) = degB m + degB n := by
    intro m n h
    apply Prod.ext
    · simp only [degB, CountableSuperPolynomialAlgebra.monomialBidegree, Prod.fst_add]
      rw [Finsupp.sum_add_index', Finset.sum_union h]
      · abel
      · intro a; simp
      · intro a b c; simp [Nat.cast_add, add_mul]
    · simp [degB, CountableSuperPolynomialAlgebra.monomialBidegree, Finset.card_union_of_disjoint h]
  have mul_disjoint : ∀ m n : (E →₀ ℕ) × Finset O, Disjoint m.2 n.2 →
      ∃ c : ℤˣ, B' m * B' n = c • B' (m.1 + n.1, m.2 ∪ n.2) :=
    superPoly_mul_disjoint R d
  have mul_nondisjoint : ∀ m n : (E →₀ ℕ) × Finset O, ¬Disjoint m.2 n.2 → B' m * B' n = 0 :=
    superPoly_mul_nondisjoint R d
  have hmulH : ∀ {i j : ℤ × ZMod 2} {x y : TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))},
      x ∈ H i → y ∈ H j → x * y ∈ H (i + j) := by
    intro i j x y hx hy
    refine Submodule.span_induction₂ (p := fun a b _ _ => a * b ∈ H (i + j))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩
      by_cases h : Disjoint m.2 n.2
      · obtain ⟨c, hc⟩ := mul_disjoint m n h
        rw [hc]
        apply (H (i + j)).smul_of_tower_mem c
        exact Submodule.subset_span ⟨(m.1 + n.1, m.2 ∪ n.2),
          (deg_add m n h).trans (congrArg₂ (· + ·) hm hn), rfl⟩
      · rw [mul_nondisjoint m n h]; exact (H (i + j)).zero_mem
    · intro a _; rw [zero_mul]; exact (H (i + j)).zero_mem
    · intro a _; rw [mul_zero]; exact (H (i + j)).zero_mem
    · intro a b c _ _ _ ha hb; rw [add_mul]; exact (H (i + j)).add_mem ha hb
    · intro a b c _ _ _ hb hc; rw [mul_add]; exact (H (i + j)).add_mem hb hc
    · intro r a b _ _ h; rw [smul_mul_assoc]; exact (H (i + j)).smul_mem r h
    · intro r a b _ _ h; rw [mul_smul_comm]; exact (H (i + j)).smul_mem r h
  letI grH : GradedRing H :=
    { hIntH.chooseDecomposition with
      one_mem := honeH
      mul_mem := fun {_ _} {_ _} hx hy => hmulH hx hy }
  have mul_comm_basis : ∀ m n : (E →₀ ℕ) × Finset O,
      B' m * B' n = ((-1 : ℤˣ) ^ (n.2.card * m.2.card)) • (B' n * B' m) := by
    intro m n
    simp only [B', B, Module.Basis.tensorProduct_apply', Algebra.TensorProduct.tmul_mul_tmul,
      ExteriorAlgebra.basis_apply, ExteriorAlgebra.ιMulti_family]
    rw [ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm, TensorProduct.tmul_smul]
    congr 2; exact mul_comm _ _
  have koszul_sign : ∀ (a : TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))) (m n : ℕ),
      ((-1 : ℤˣ) ^ (n * m)) • a = if (m : ZMod 2) = 1 ∧ (n : ZMod 2) = 1 then -a else a := by
    intro a m n
    simp only [ZMod.natCast_eq_one_iff_odd]
    by_cases hm : Odd m
    · by_cases hn : Odd n
      · rw [ite_eq_left ⟨hm, hn⟩, (hn.mul hm).neg_one_pow]; simp
      · rw [ite_eq_right (by tauto), ((Nat.not_odd_iff_even.mp hn).mul_right m).neg_one_pow]; simp
    · rw [ite_eq_right (by tauto), ((Nat.not_odd_iff_even.mp hm).mul_left n).neg_one_pow]; simp
  have supercomm : ∀ {i j : ℤ × ZMod 2} {x y : TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))},
      x ∈ H i → y ∈ H j → x * y = if i.2 = 1 ∧ j.2 = 1 then -(y * x) else y * x := by
    intro i j x y hx hy
    refine Submodule.span_induction₂
      (p := fun a b _ _ => a * b = if i.2 = 1 ∧ j.2 = 1 then -(b * a) else b * a)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩
      rw [mul_comm_basis, koszul_sign]
      have hi : (m.2.card : ZMod 2) = i.2 := congrArg Prod.snd hm
      have hj : (n.2.card : ZMod 2) = j.2 := congrArg Prod.snd hn
      rw [hi, hj]
    · intro a _; simp
    · intro a _; simp
    · intro a b c _ _ _ ha hb
      split_ifs at ha hb ⊢ <;> simp only [add_mul, mul_add, ha, hb, neg_add]
    · intro a b c _ _ _ hb hc
      split_ifs at hb hc ⊢ <;> simp only [add_mul, mul_add, hb, hc, neg_add]
    · intro r a b _ _ h
      split_ifs at h ⊢ <;> simp only [smul_mul_assoc, mul_smul_comm, h, smul_neg]
    · intro r a b _ _ h
      split_ifs at h ⊢ <;> simp only [smul_mul_assoc, mul_smul_comm, h, smul_neg]
  haveI : SupercommutativeAlgebra (TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))) H :=
    { toSupercommutativeRing := {
        grading := fun i => (H i).toAddSubgroup
        graded := {
          toGradedMonoid := {
            one_mem := by simpa using (SetLike.GradedOne.one_mem (A := H))
            mul_mem := by
              intro i j x y hx hy
              simpa using (SetLike.GradedMul.mul_mem (A := H) hx hy)
          }
          toDecomposition := {
            decompose' := DirectSum.decompose H
            left_inv := (DirectSum.decompose H).left_inv
            right_inv := (DirectSum.decompose H).right_inv
          }
        }
        supercomm := by
          intro i j x y hx hy
          exact supercomm hx hy
      }
      grading_eq_ringGrading := fun i => rfl
      algebraMap_mem_zero := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]; exact (H (0, 0)).smul_mem c honeH }
  let D : Type := {a : ℕ // 0 < a}
  let EI : Type := {a : D // Even ((d a : ℤ))}
  let OI : Type := {a : D // Odd ((d a : ℤ))}
  let eE : EI ≃ E := (Equiv.refl D).subtypeEquiv (fun a => Int.even_natCast (d a))
  let eO : OI ≃ O := (Equiv.refl D).subtypeEquiv (fun a => Int.odd_natCast (d a))
  let fe : (OI →₀ R) ≃ₗ[R] (O →₀ R) := Finsupp.domLCongr eO
  let pe : MvPolynomial EI R ≃ₐ[R] MvPolynomial E R := MvPolynomial.renameEquiv R eE
  let xe : ExteriorAlgebra R (OI →₀ R) ≃ₐ[R] ExteriorAlgebra R (O →₀ R) :=
    AlgEquiv.ofAlgHom (ExteriorAlgebra.map fe.toLinearMap)
      (ExteriorAlgebra.map fe.symm.toLinearMap) (by ext x; simp [fe]) (by ext x; simp [fe])
  let transport : TensorProduct R (MvPolynomial EI R) (ExteriorAlgebra R (OI →₀ R)) ≃ₐ[R]
      TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R)) :=
    Algebra.TensorProduct.congr pe xe
  let bGen : ℕ+ → TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R)) := fun a =>
    transport (HodgeAtoms.bulkGenerator R (fun i : D => (d i : ℤ)) (a : D))
  have hbGen_even : ∀ (a : ℕ+) (h : Even (d a)), bGen a = B' (Finsupp.single ⟨a, h⟩ 1, ∅) := by
    intro a h
    have hZ : Even ((d a : ℤ)) := (Int.even_natCast (d a)).2 h
    have hsubE : eE ⟨(a : D), hZ⟩ = (⟨a, h⟩ : E) := Subtype.ext rfl
    calc bGen a = MvPolynomial.X ⟨a, h⟩ ⊗ₜ[R] 1 := by
          simp [bGen, transport, Algebra.TensorProduct.congr_apply,
            Algebra.TensorProduct.map_tmul, HodgeAtoms.bulkGenerator, h,
            pe, MvPolynomial.renameEquiv_apply, hsubE, Int.even_natCast]
      _ = B' (Finsupp.single ⟨a, h⟩ 1, ∅) := by
          simp [B', B, Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials,
            ExteriorAlgebra.basis_apply]; rfl
  have hbGen_odd : ∀ (a : ℕ+) (ho : Odd (d a)), bGen a = B' (0, {⟨a, ho⟩}) := by
    intro a ho
    have h : ¬Even (d a) := Nat.not_even_iff_odd.mpr ho
    have hZ : Odd ((d a : ℤ)) := (Int.odd_natCast (d a)).2 ho
    have hsubO : eO ⟨(a : D), hZ⟩ = (⟨a, ho⟩ : O) := Subtype.ext rfl
    calc bGen a = 1 ⊗ₜ[R] ExteriorAlgebra.ι R (Finsupp.single ⟨a, ho⟩ 1) := by
          simp [bGen, transport, Algebra.TensorProduct.congr_apply,
            Algebra.TensorProduct.map_tmul, HodgeAtoms.bulkGenerator, h,
            xe, fe, Int.even_natCast, hsubO]
      _ = B' (0, {⟨a, ho⟩}) := by
          simp only [B', B, Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials]
          rw [ExteriorAlgebra.basis_apply_ofCard (s_card := Finset.card_singleton _)]
          simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_succ_apply,
            ExteriorAlgebra.ιMulti_zero_apply, mul_one, Function.comp_apply]
          congr 1
          have ha : (Set.powersetCard.ofFinEmbEquiv.symm
              (Set.powersetCard.ofCard (Finset.card_singleton (⟨a, ho⟩ : O)))) 0 =
                (⟨a, ho⟩ : O) := by
            apply Finset.mem_singleton.mp
            exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
              (Set.powersetCard.ofCard (Finset.card_singleton (⟨a, ho⟩ : O))) _).mp ⟨0, rfl⟩
          simp [ha]
  have hbGen_mem : ∀ a : ℕ+, bGen a ∈ H (2 - (d a : ℤ), (d a : ZMod 2)) := by
    intro a
    by_cases h : Even (d a)
    · rw [hbGen_even a h]
      exact Submodule.subset_span ⟨_, by simp [CountableSuperPolynomialAlgebra.monomialBidegree, h.natCast_zmod_two], rfl⟩
    · have ho : Odd (d a) := Nat.not_even_iff_odd.mp h
      rw [hbGen_odd a ho]
      exact Submodule.subset_span ⟨_, by simp [CountableSuperPolynomialAlgebra.monomialBidegree, ho.natCast_zmod_two], rfl⟩
  let FBulk := bulkCoordinateIdealFiltration H bGen (fun a => ⟨_, hbGen_mem a⟩)
  let JB : ℕ → Ideal SuperPoly := fun n => (FBulk.val ⟨n + 1, Nat.zero_lt_succ n⟩).val
  have hGB_eq : ∀ w, GB w = Submodule.span R (B' '' {m | (degB m).1 = w}) := by
    intro w
    change (⨆ p : ZMod 2, H (w, p)) = _
    simp only [hH_eq, Submodule.iSup_span]
    congr 1; ext x
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, m, hm, rfl⟩
      exact ⟨m, congrArg Prod.fst hm, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨(degB m).2, m, Prod.ext hm rfl, rfl⟩
  have hGB_int : DirectSum.IsInternal GB := by
    have h : GB = fun w => Submodule.span R (B' '' {m | (degB m).1 = w}) := funext hGB_eq
    rw [h]; exact partitionB (fun m => (degB m).1)
  have hGB_one : (1 : SuperPoly) ∈ GB 0 := (le_iSup (fun p => H (0, p)) 0) honeH
  have hGB_mul : ∀ u v (x : GB u) (y : GB v), (x : SuperPoly) * y ∈ GB (u + v) := by
    intro u v x y
    refine Submodule.iSup_induction (fun p => H (u, p))
      (motive := fun a : SuperPoly => a * (y : SuperPoly) ∈ GB (u + v)) x.2 ?_ ?_ ?_
    · intro p a ha
      refine Submodule.iSup_induction (fun q => H (v, q))
        (motive := fun c : SuperPoly => a * c ∈ GB (u + v)) y.2 ?_ ?_ ?_
      · intro q c hc
        exact (le_iSup (fun r => H (u + v, r)) (p + q))
          (hmulH (i := (u, p)) (j := (v, q)) ha hc)
      · rw [mul_zero]; exact (GB (u + v)).zero_mem
      · intro c c' hc hc'; rw [mul_add]; exact (GB (u + v)).add_mem hc hc'
    · rw [zero_mul]; exact (GB (u + v)).zero_mem
    · intro a a' ha ha'; rw [add_mul]; exact (GB (u + v)).add_mem ha ha'
  letI grGB : GradedRing GB :=
    { hGB_int.chooseDecomposition with
      one_mem := hGB_one
      mul_mem := fun {u v} {x y} hx hy => hGB_mul u v ⟨x, hx⟩ ⟨y, hy⟩ }
  have hJB_hom : ∀ n, Ideal.IsHomogeneous GB (JB n) := by
    intro n
    change Ideal.IsHomogeneous GB
      (Ideal.span {x | (∃ i : {a : ℕ+ // a ≤ ⟨n + 1, Nat.zero_lt_succ n⟩},
          bGen i.1 ^ (n + 1) = x) ∨
        ∃ a : {a : ℕ+ // ⟨n + 1, Nat.zero_lt_succ n⟩ < a}, bGen a.1 = x})
    have hg : ∀ a : ℕ+, SetLike.IsHomogeneousElem GB (bGen a) := fun a =>
      ⟨2 - (d a : ℤ), (le_iSup (fun p => H (2 - (d a : ℤ), p)) (d a : ZMod 2)) (hbGen_mem a)⟩
    apply Ideal.homogeneous_span
    intro x hx
    rcases hx with ⟨i, rfl⟩ | ⟨a, rfl⟩
    · have hpow : ∀ k : ℕ, SetLike.IsHomogeneousElem GB (bGen i.1 ^ k) := by
        intro k; induction k with
        | zero => simpa using SetLike.isHomogeneousElem_one GB
        | succ k ih => simpa only [pow_succ] using ih.mul (hg i.1)
      exact hpow _
    · exact hg a.1
  -- Finiteness of Surv n and characterization of JB n via Surv n
  have hSurv_fin : ∀ n, (Surv n).Finite := fun n => superPoly_surv_finite d n
  have hJB_iff : ∀ n (x : SuperPoly), x ∈ JB n ↔ ∀ mb ∈ Surv n, B.repr x mb = 0 :=
    fun n x => superPoly_jb_iff R d n bGen hbGen_even hbGen_odd x H
      (fun a => ⟨_, hbGen_mem a⟩)
  refine ⟨JB, hGB_int, hGB_one, hGB_mul,
    fun n => FBulk.property ⟨n + 1, Nat.zero_lt_succ n⟩,
    fun n => (FBulk.val ⟨n + 1, Nat.zero_lt_succ n⟩).property.2, ?_, hSurv_fin, hJB_iff⟩
  intro hInt n x hx w
  have hdecomp : (LinearEquiv.ofBijective (DirectSum.coeLinearMap GB) hInt).symm x =
      DirectSum.decompose GB x := by
    apply hInt.injective
    exact ((LinearEquiv.ofBijective (DirectSum.coeLinearMap GB) hInt).apply_symm_apply x).trans
      ((DirectSum.decompose GB).symm_apply_apply x).symm
  rw [hdecomp]
  exact (Ideal.IsHomogeneous.mem_iff GB (hJB_hom n)).mp hx w

end HodgeAtoms.BlowupCoefficientRings
