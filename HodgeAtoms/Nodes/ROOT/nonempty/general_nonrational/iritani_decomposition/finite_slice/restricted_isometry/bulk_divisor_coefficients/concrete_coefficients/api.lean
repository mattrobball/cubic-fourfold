module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.laurent_coefficient_curve_derivation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.curve_derivation_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.laurent_matrix_recursion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api

public noncomputable section

open CategoryTheory
open scoped Classical TensorProduct
namespace HodgeAtoms
open BlowupCoefficientRings

local notation "Pos" => {a : ℕ // 0 < a}
local notation "OddIdx[" d "]" => {a : Pos // Odd (d a)}

/-- The product coefficient functional under the curve derivation. -/
theorem productCoeffFun_curveDerivation
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    {M Λ : Type} [AddCommMonoid M] [AddCommGroup Λ]
    (degC : M →+ ℤ) (wt : M →+ ℝ) (d : {a : ℕ // 0 < a} → ℕ) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
        laur.2.2.2.1 M inferInstance degC wt d)
      {J : Type} [LinearOrder J] (val : M → Λ) (enum : J ≃ {a : ℕ // 0 < a})
      (A : AlgCat.{0} ℂ) (τ : TopologicalSpace A) (z a : A) (Q : M → A)
      (b : {k : ℕ // 0 < k} → A)
      (_ : LaurentConeBulkCoordinatesOn degA laur M degC wt d data A τ z a Q b)
      (ops : LaurentConeBulkOperators A M d z a Q b)
      (h : A = coneBulkCompletedAlgebra data)
      (χ : M →+ ℂ) (η : Λ →+ ℂ) (hη : ∀ c, η (val c) = χ c) (w : ℂ)
      (n : ℕ) (l : Λ × ℤ) (m : J →₀ ℕ) (x : A),
      productCoeffFun laur data (CategoryTheory.eqToIso h).toAlgEquiv val enum n l m
          (ops.curveDerivation χ w x) =
        (η l.1 + (l.2 : ℂ) * w) *
          productCoeffFun laur data (CategoryTheory.eqToIso h).toAlgEquiv val enum n l m x := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro data J _ val enum A τ z a Q b hc ops h χ η hη w n l m x
  by_cases hl : l.1 ∈ Set.range val
  · have hηch : η l.1 = χ (Classical.choose hl) := by
      rw [← hη (Classical.choose hl), Classical.choose_spec hl]
    by_cases hrep : ∃ j, Odd (d (enum j)) ∧ 1 < m j
    · simp [productCoeffFun, hl, hrep]
    · simp only [productCoeffFun, dite_eq_left hl, ite_eq_right hrep]
      rw [LaurentConeBulkOperators.laurentCoefficient_curveDerivation
        degA hdegA laur M degC wt d data A τ z a Q b hc ops h χ w
        (Classical.choose hl)
        ((Finsupp.domCongr enum m).subtypeDomain (fun b' => Even (d b')),
          (Finsupp.domCongr enum m).support.subtype (fun b' => Odd (d b')))
        x n l.2]
      rw [hηch]
      ring
  · simp [productCoeffFun, hl]


section

attribute [local instance] laurCommRing laurAlgebra

/-- Linear coefficient maps for reading sections in the evaluated product. -/
def productCoeffLinear
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M Λ : Type} [AddCommMonoid M] [AddCommGroup Λ]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance degM wt db)
    {A : Type} [Ring A] [Algebra ℂ A]
    (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    {J : Type} [LinearOrder J]
    (val : M → Λ) (enum : J ≃ {a : ℕ // 0 < a})
    (n : ℕ) (l : Λ × ℤ) (m : J →₀ ℕ) : A →ₗ[ℂ] ℂ where
  toFun := productCoeffFun laur data e val enum n l m
  map_add' := productCoeffFun_add laur data e val enum n l m
  map_smul' := productCoeffFun_smul laur data e val enum n l m


/-- Evaluation of the linear functional on a section coefficient. -/
theorem productCoeffLinear_apply
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M Λ : Type} [AddCommMonoid M] [AddCommGroup Λ]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance degM wt db)
    {A : Type} [Ring A] [Algebra ℂ A]
    (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    {J : Type} [LinearOrder J]
    (val : M → Λ) (enum : J ≃ {a : ℕ // 0 < a})
    (n : ℕ) (l : Λ × ℤ) (m : J →₀ ℕ) (x : A) :
    productCoeffLinear laur data e val enum n l m x =
      productCoeffFun laur data e val enum n l m x := by
  unfold productCoeffLinear
  rfl

/-- Formula in terms of the Laurent coefficient, with the ordering sign. -/
theorem productCoeffFun_eq
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M Λ : Type} [AddCommMonoid M] [AddCommGroup Λ]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance degM wt db)
    {A : Type} [Ring A] [Algebra ℂ A]
    (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    {J : Type} [LinearOrder J]
    (val : M → Λ) (enum : J ≃ {a : ℕ // 0 < a})
    (n : ℕ) (l : Λ × ℤ) (m : J →₀ ℕ) (w : A) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    productCoeffFun laur data e val enum n l m w =
      let m' := Finsupp.domCongr enum m
      if hl : l.1 ∈ Set.range val then
        if ∃ j, Odd (db (enum j)) ∧ 1 < m j then 0 else
          (bulkKoszulSign (fun b => (db b : ℤ)) (enum ∘ (m.toMultiset.sort (· ≤ ·)).get) : ℂ) *
            laur.presentation.coefficient n l.2
              (coneBulkCoefficient data (Classical.choose hl)
                (m'.subtypeDomain (fun b => Even (db b)),
                  m'.support.subtype (fun b => Odd (db b))) (e w))
      else 0 := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  rfl

/-- Repeating an odd generator kills a signed coefficient. -/
theorem productCoeffFun_repeated
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M Λ : Type} [AddCommMonoid M] [AddCommGroup Λ]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance degM wt db)
    {A : Type} [Ring A] [Algebra ℂ A]
    (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    {J : Type} [LinearOrder J]
    (val : M → Λ) (enum : J ≃ {a : ℕ // 0 < a})
    (n : ℕ) (l : Λ × ℤ) (m : J →₀ ℕ) (x : A)
    (hr : ∃ i, Odd (2 - (db (enum i) : ℤ)) ∧ 1 < m i) :
    productCoeffFun laur data e val enum n l m x = 0 := by
  have hr' : ∃ i, Odd (db (enum i)) ∧ 1 < m i := by
    obtain ⟨i,hi,hm⟩ := hr
    refine ⟨i,?_,hm⟩
    rw [Int.odd_sub] at hi
    exact Nat.not_even_iff_odd.mp fun he =>
      (by decide : ¬ Odd (2 : ℤ)) (hi.mpr ((Int.even_natCast _).mpr he))
  simp [productCoeffFun, hr']

/-- The coefficient of the unit is supported only at the zero triple. -/
theorem productCoeffFun_one
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M Λ : Type} [AddCommMonoid M] [AddCommGroup Λ]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance degM wt db)
    {A : Type} [Ring A] [Algebra ℂ A]
    (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    {J : Type} [LinearOrder J]
    (val : M → Λ) (enum : J ≃ {a : ℕ // 0 < a})
    (n : ℕ) (l : Λ × ℤ) (m : J →₀ ℕ)
    (hval : Function.Injective val) (hzero : val 0 = 0) :
    productCoeffFun laur data e val enum n l m 1 =
      if n = 0 ∧ l = 0 ∧ m = 0 then 1 else 0 := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  by_cases hl : l.1 ∈ Set.range val
  · have hc : Classical.choose hl = 0 ↔ l.1 = 0 := by
      rw [← hval.eq_iff, Classical.choose_spec hl, hzero]
    simp only [productCoeffFun, dite_eq_left hl, map_one, coneBulkCoefficient_one_eq_ite, hc]
    by_cases hm : m = 0
    · subst m
      have hs : bulkKoszulSign (fun b => (db b : ℤ))
          (enum ∘ ((0 : J →₀ ℕ).toMultiset.sort (· ≤ ·)).get) = 1 := by
        simp [bulkKoszulSign_pow_eq]
      rw [hs]
      rcases l with ⟨p,k⟩
      have hemp : (∅ : Finset Pos).subtype (fun b => Odd (db b)) = ∅ := by ext; simp
      by_cases hp : p = 0 <;> simp [hp, hemp, laurentCoefficient_one, Prod.ext_iff]
    · rw [ite_eq_right (show ¬ (n = 0 ∧ l = 0 ∧ m = 0) from fun h => hm h.2.2)]
      split_ifs with hr hidx
      · rfl
      · have hle : ∀ j, Odd (db (enum j)) → m j ≤ 1 :=
          fun j hj => le_of_not_gt fun h => hr ⟨j,hj,h⟩
        have hrec := reconstruct_idx enum db m hle
        dsimp only at hrec
        rw [(Prod.mk.inj hidx.2).1, (Prod.mk.inj hidx.2).2] at hrec
        exact (hm (by simpa using hrec.symm)).elim
      · rw [map_zero, mul_zero]
  · have hn : l ≠ 0 := by
      rintro rfl
      exact hl ⟨0,hzero⟩
    simp [productCoeffFun, hl, hn]

/-- The loop generator raises the loop index by one. -/
theorem productCoeffFun_z_mul
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M Λ : Type} [AddCommMonoid M] [AddCommGroup Λ]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance degM wt db)
    {A : Type} [Ring A] [Algebra ℂ A]
    (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    {J : Type} [LinearOrder J]
    (val : M → Λ) (enum : J ≃ {a : ℕ // 0 < a})
    (n : ℕ) (l : Λ × ℤ) (m : J →₀ ℕ)
    (hd : du < 0) (z x : A)
    (hz : e z = (laurentConeBulkGenerators du laur M degM wt db data).1) :
    productCoeffFun laur data e val enum n l m (z * x) =
      if 1 ≤ n then productCoeffFun laur data e val enum (n - 1) l m x else 0 := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  by_cases hl : l.1 ∈ Set.range val
  · by_cases hr : ∃ j, Odd (db (enum j)) ∧ 1 < m j
    · simp [productCoeffFun, hl, hr]
    simp only [productCoeffFun, dite_eq_left hl, ite_eq_right hr, map_mul, hz]
    rw [(laurentConeBulkGenerators_z_a du laur M degM wt db data).1,
      (coneBulkCoefficient_scalar_both data _ _ _ (e x)).1]
    have h := laurentCoefficient_z_mul hd laur n l.2
      (coneBulkCoefficient data (Classical.choose hl)
        ((Finsupp.domCongr enum m).subtypeDomain (fun i => Even (db i)),
          (Finsupp.domCongr enum m).support.subtype (fun i => Odd (db i))) (e x))
    rw [h]
    split <;> simp
  · simp [productCoeffFun, hl]

end

/-- Reindexing the left derivative in arbitrary ordered bulk variables. -/
theorem productCoeffFun_bulkDerivative
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    {M Λ : Type} [AddCommMonoid M] [AddCommGroup Λ]
    (degC : M →+ ℤ) (wt : M →+ ℝ) (d : {a : ℕ // 0 < a} → ℕ) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
        laur.2.2.2.1 M inferInstance degC wt d)
      {J : Type} [LinearOrder J] (val : M → Λ) (enum : J ≃ {a : ℕ // 0 < a})
      (A : AlgCat.{0} ℂ) (τ : TopologicalSpace A) (z a : A) (Q : M → A)
      (b : {k : ℕ // 0 < k} → A)
      (_ : LaurentConeBulkCoordinatesOn degA laur M degC wt d data A τ z a Q b)
      (ops : LaurentConeBulkOperators A M d z a Q b)
      (h : A = coneBulkCompletedAlgebra data)
      (j : J) (n : ℕ) (l : Λ × ℤ) (m : J →₀ ℕ) (x : A),
      (¬ ∃ i, Odd (2 - (d (enum i) : ℤ)) ∧ 1 < m i) →
      productCoeffFun laur data (eqToIso h).toAlgEquiv val enum n l m
          (ops.bulkDerivative (enum j) x) =
        (fourierLeftBulkCoefficient (fun i => 2 - (d (enum i) : ℤ)) j m : ℂ) *
          productCoeffFun laur data (eqToIso h).toAlgEquiv val enum n l
            (m + Finsupp.single j 1) x := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro data J _ val enum A τ z a Q b hc ops h j n l m x hm
  let θ : J → ℤ := fun i => 2 - (d (enum i) : ℤ)
  have hp : ∀ i, Odd (2 - (d (enum i) : ℤ)) ↔ Odd (d (enum i)) := by
    intro i
    rw [Int.odd_sub]
    simp [show ¬ Odd (2 : ℤ) by decide, Int.even_natCast, Nat.not_even_iff_odd]
  have hm' : ∀ i, Odd (d (enum i)) → m i ≤ 1 :=
    fun i hi => le_of_not_gt fun H => hm ⟨i,(hp i).mpr hi,H⟩
  have hnr : ¬ ∃ i, Odd (d (enum i)) ∧ 1 < m i :=
    fun ⟨i,hi,hlt⟩ => (hm' i hi).not_gt hlt
  by_cases hl : l.1 ∈ Set.range val
  · simp only [productCoeffFun, dite_eq_left hl, ite_eq_right hnr]
    rw [coneBulkCoefficient_bulkDerivative_eq degA hdegA laur M degC wt d data
      A τ z a Q b hc ops h (enum j)]
    let u := Finsupp.domCongr enum m
    let v := Finsupp.domCongr enum (m + Finsupp.single j 1)
    let S := u.support.subtype (fun a => Odd (d a))
    let E := u.subtypeDomain (fun a => Even (d a))
    have hv (i : Pos) : v i = u i + if enum j = i then 1 else 0 := by
      simp [v, u, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
        Finsupp.single_apply, Equiv.eq_symm_apply]
    have hu : u (enum j) = m j := by
      simp [u, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
    by_cases hr : Odd (d (enum j)) ∧ m j ≠ 0
    · have hmem : (⟨enum j,hr.1⟩ : OddIdx[d]) ∈ S := by
        rw [Finset.mem_subtype, Finsupp.mem_support_iff, hu]
        exact hr.2
      have he := Nat.not_even_iff_odd.mpr hr.1
      rw [dite_eq_right he, ite_eq_left hmem, map_zero, mul_zero,
        fourierLeftBulkCoefficient_eq_zero_of_repeated_odd _ _ _
          ⟨j,(hp j).mpr hr.1,by simpa using Nat.pos_of_ne_zero hr.2⟩, Int.cast_zero, zero_mul]
    have hnext : ∀ i, Odd (d (enum i)) → (m + Finsupp.single j (1 : ℕ) : J →₀ ℕ) i ≤ 1 := by
      intro i hi
      by_cases hij : j = i
      · subst i
        have hz : m j = 0 := Classical.byContradiction fun hn => hr ⟨hi,hn⟩
        simp [hz]
      · simpa [Finsupp.single_apply,hij] using hm' i hi
    have hn : ¬ ∃ i, Odd (d (enum i)) ∧ 1 < (m + Finsupp.single j (1 : ℕ) : J →₀ ℕ) i :=
      fun ⟨i,hi,hlt⟩ => (hnext i hi).not_gt hlt
    have hn' : ¬ ∃ i, Odd (θ i) ∧ 1 < m i + Finsupp.single j 1 i :=
      fun ⟨i,hi,hlt⟩ => (hnext i ((hp i).mp hi)).not_gt hlt
    rw [ite_eq_right hn, fourierLeftBulkCoefficient_of_not_repeated θ j m hn',
      bulkKoszulSign_sgn_eq enum d m hm' θ (fun _ => rfl),
      bulkKoszulSign_sgn_eq enum d _ hnext θ (fun _ => rfl)]
    try dsimp only
    by_cases he : Even (d (enum j))
    · have hE : v.subtypeDomain (fun a => Even (d a)) =
          E + Finsupp.single ⟨enum j,he⟩ 1 := by
        ext i
        rw [Finsupp.subtypeDomain_apply, hv, Finsupp.add_apply, Finsupp.single_apply]
        simp [E, Subtype.ext_iff]
      have hS : v.support.subtype (fun a => Odd (d a)) = S := by
        ext i
        have hne : enum j ≠ i.val := fun e =>
          Nat.not_odd_iff_even.mpr he (e.symm ▸ i.property)
        simp only [S, Finset.mem_subtype, Finsupp.mem_support_iff, hv, ite_eq_right hne, add_zero]
      have hno : ¬ Odd (θ j) := fun ho => Nat.not_odd_iff_even.mpr he ((hp j).mp ho)
      dsimp only [v] at hE hS
      rw [dite_eq_left he, map_smul, smul_eq_mul, hE, hS, ite_eq_right hno]
      have hEj : E ⟨enum j,he⟩ = m j := hu
      dsimp only [E,u] at hEj
      rw [hEj]
      push_cast
      ring
    · have ho := Nat.not_even_iff_odd.mp he
      let k : OddIdx[d] := ⟨enum j,ho⟩
      have hz : m j = 0 := Classical.byContradiction fun hn => hr ⟨ho,hn⟩
      have hk : k ∉ S := by
        simp [S, k, Finsupp.mem_support_iff, hu, hz]
      have hE : v.subtypeDomain (fun a => Even (d a)) = E := by
        ext i
        have hne : enum j ≠ i.val := fun e => he (e.symm ▸ i.property)
        simp only [E, Finsupp.subtypeDomain_apply, hv, ite_eq_right hne, add_zero]
      have hS : v.support.subtype (fun a => Odd (d a)) = insert k S := by
        ext i
        by_cases hi : i = k
        · subst i
          simp [Finsupp.mem_support_iff, hv, k]
        have hne : enum j ≠ i.val := fun e => hi (Subtype.ext e.symm)
        simp only [S, Finset.mem_insert, hi, false_or, Finset.mem_subtype,
          Finsupp.mem_support_iff, hv, ite_eq_right hne, add_zero]
      have hθ : Odd (θ j) := (hp j).mpr ho
      dsimp only [v] at hE hS
      rw [dite_eq_right he, ite_eq_right hk, map_smul, smul_eq_mul, hE, hS,
        ite_eq_left hθ, hz, m_sum_odd_lt_eq_card enum d m hm' j]
      have hi := bulkKoszulSign_odd_insert enum d θ (fun _ => rfl) S k hk
      simp only [k, Equiv.symm_apply_apply] at hi
      have hs : ∀ {q : ℕ} (f : Fin q → J),
          bulkKoszulSign θ f * bulkKoszulSign θ f = 1 := by
        intro q f
        rw [bulkKoszulSign_pow_eq, ← mul_pow]
        simp
      have hcancel {q : ℕ} (a b : ℤ) (f : Fin q → J) :
          a * b * bulkKoszulSign θ f * bulkKoszulSign θ f = a * b := by
        rw [mul_assoc, hs, mul_one]
      have hsign := congrArg (fun z : ℤ => z * bulkKoszulSign θ
        (((insert k S).sort (· ≤ ·)).map (fun a => enum.symm a.val)).get) hi
      try dsimp only at hsign
      rw [hcancel] at hsign
      have hcast := congrArg (fun a : ℤ => (a : ℂ)) hsign
      try dsimp only at hcast
      push_cast at hcast ⊢
      try simp only [zero_add, mul_one]
      rw [← mul_assoc, mul_comm _ ((-1 : ℂ) ^ _)]
      conv_rhs => rw [← mul_assoc]
      exact congrArg₂ (fun a b : ℂ => a * b) hcast (Eq.refl
        (laur.presentation.coefficient n l.2
          (coneBulkCoefficient data (Classical.choose hl) (E, insert k S)
            ((eqToIso h).toAlgEquiv x))))
  · simp [productCoeffFun, hl]

end HodgeAtoms
