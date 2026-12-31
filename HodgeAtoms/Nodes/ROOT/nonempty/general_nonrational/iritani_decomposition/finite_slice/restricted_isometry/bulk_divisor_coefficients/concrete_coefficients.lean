module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.cone_bulk_coefficient_bulk_derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.bulk_weight_derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.filtration_limit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_coefficient_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.coneBulkSuperParityMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_dense_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.degreewiseCompletionLevelLift_continuous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.ConeBulkSuperPoly
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.LinearAlgebra.TensorProduct.Basis

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped DirectSum TensorProduct Classical BigOperators

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "Pos" => {a : ℕ // 0 < a}
local notation "EvenIdx[" d "]" => {a : Pos // Even (d a)}
local notation "OddIdx[" d "]" => {a : Pos // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" d "]" =>
  (MvPolynomial EvenIdx[d] ℂ ⊗[ℂ] ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))
local notation "OddBasis[" d "]" =>
  Module.Basis.ExteriorAlgebra
    (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d]))
local notation "BulkBasis[" d "]" =>
  Module.Basis.tensorProduct (MvPolynomial.basisMonomials EvenIdx[d] ℂ) OddBasis[d]
local notation "Raw[" S "," C "," d "]" => ((S ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ] BulkPoly[d])

/-- Every bulk basis monomial is a product of bulk generators. -/
theorem exists_word_bulkBasis (d : Pos → ℕ) (mb : BulkIndex[d]) :
    ∃ L : List Pos, (L.map (natBulkGenerator ℂ d)).prod = BulkBasis[d] mb := by
  classical
  let W : Submonoid BulkPoly[d] := Submonoid.closure (Set.range (natBulkGenerator ℂ d))
  have heven : ∀ m : EvenIdx[d] →₀ ℕ,
      (MvPolynomial.monomial m (1 : ℂ)) ⊗ₜ[ℂ]
        (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ)) ∈ W := by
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
  refine ⟨l.map g, ?_⟩
  rw [List.map_map, ← hprod]
  exact congrArg List.prod (List.map_congr_left hg |>.trans (List.map_id l))

section

variable {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)

local instance laurCommRing : CommRing laur.1 := laur.2.1
local instance laurAlgebra : Algebra ℂ laur.1 := laur.2.2.1

/-- The coefficient functional on the target completion used in
`evaluatedProduct_coefficients_general` with arbitrary exponent group `Λ` and map `val` from the
curve monoid. -/
noncomputable def productCoeffFun
    {M Λ : Type} [AddCommMonoid M] [AddCommGroup Λ]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance degM wt db)
    {A : Type} [Ring A] [Algebra ℂ A]
    (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    {J : Type} [LinearOrder J]
    (val : M → Λ) (enum : J ≃ {a : ℕ // 0 < a})
    (n : ℕ) (l : Λ × ℤ) (m : J →₀ ℕ) (w : A) : ℂ :=
  let m' := Finsupp.domCongr enum m
  if hl : l.1 ∈ Set.range val then
    if ∃ j, Odd (db (enum j)) ∧ 1 < m j then 0 else
      (bulkKoszulSign (fun b => (db b : ℤ)) (enum ∘ (m.toMultiset.sort (· ≤ ·)).get) : ℂ) *
        laur.presentation.coefficient n l.2
          (coneBulkCoefficient data (Classical.choose hl)
            (m'.subtypeDomain (fun b => Even (db b)),
              m'.support.subtype (fun b => Odd (db b))) (e w))
  else 0

/-- The product coefficient functional is additive in its target element. -/
theorem productCoeffFun_add
    {M Λ : Type} [AddCommMonoid M] [AddCommGroup Λ]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance degM wt db)
    {A : Type} [Ring A] [Algebra ℂ A]
    (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    {J : Type} [LinearOrder J]
    (val : M → Λ) (enum : J ≃ {a : ℕ // 0 < a})
    (n : ℕ) (l : Λ × ℤ) (m : J →₀ ℕ) (x y : A) :
    productCoeffFun laur data e val enum n l m (x + y) =
      productCoeffFun laur data e val enum n l m x +
        productCoeffFun laur data e val enum n l m y := by
  simp only [productCoeffFun]
  split_ifs with hl hrep
  · simp
  · rw [map_add, map_add, map_add]
    ring
  · simp

/-- The product coefficient functional is complex-linear in its target element. -/
theorem productCoeffFun_smul
    {M Λ : Type} [AddCommMonoid M] [AddCommGroup Λ]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance degM wt db)
    {A : Type} [Ring A] [Algebra ℂ A]
    (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    {J : Type} [LinearOrder J]
    (val : M → Λ) (enum : J ≃ {a : ℕ // 0 < a})
    (n : ℕ) (l : Λ × ℤ) (m : J →₀ ℕ) (c : ℂ) (x : A) :
    productCoeffFun laur data e val enum n l m (c • x) =
      c * productCoeffFun laur data e val enum n l m x := by
  simp only [productCoeffFun]
  split_ifs with hl hrep
  · simp
  · rw [map_smul, map_smul, map_smul, smul_eq_mul]
    ring
  · simp

end

/-- The even-coordinate form of the basis coefficient of the bulk derivative. -/
theorem bulkBasis_repr_bulkSuperPDerivative_even_shift
    (d : Pos → ℕ) (k : Pos) (hk : Even (d k))
    (mb mb' : BulkIndex[d]) :
    BulkBasis[d].repr (bulkSuperPDerivative d k (BulkBasis[d] mb')) mb =
      if mb' = (mb.1 + Finsupp.single (⟨k, hk⟩ : EvenIdx[d]) 1, mb.2) then
        ((mb.1 ⟨k, hk⟩ : ℕ) + 1 : ℂ)
      else 0 := by
  rw [bulkBasis_repr_bulkSuperPDerivative_even d k hk mb mb']
  by_cases h : mb' = (mb.1 + Finsupp.single (⟨k, hk⟩ : EvenIdx[d]) 1, mb.2)
  · rw [if_pos h]
    subst h
    have hcond : (mb.1 + Finsupp.single (⟨k, hk⟩ : EvenIdx[d]) 1, mb.2).2 = mb.2 ∧
        mb.1 = (mb.1 + Finsupp.single (⟨k, hk⟩ : EvenIdx[d]) 1) -
          Finsupp.single (⟨k, hk⟩ : EvenIdx[d]) 1 := by
      constructor
      · rfl
      · ext i
        simp [Finsupp.sub_apply, Finsupp.add_apply]
    rw [if_pos hcond]
    have hkval : (mb.1 + Finsupp.single (⟨k, hk⟩ : EvenIdx[d]) (1 : ℕ)) ⟨k, hk⟩ =
        mb.1 ⟨k, hk⟩ + 1 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
    rw [hkval]
    push_cast
    ring
  · rw [if_neg h]
    by_cases hcond : mb.2 = mb'.2 ∧
        mb.1 = mb'.1 - Finsupp.single (⟨k, hk⟩ : EvenIdx[d]) 1
    · rw [if_pos hcond]
      have hzero : mb'.1 ⟨k, hk⟩ = 0 := by
        by_contra hne
        apply h
        have hkpos : 0 < mb'.1 ⟨k, hk⟩ := Nat.pos_of_ne_zero hne
        have hval : mb'.1 ⟨k, hk⟩ = mb.1 ⟨k, hk⟩ + 1 := by
          have h1 := congrArg (fun f : EvenIdx[d] →₀ ℕ => f ⟨k, hk⟩) hcond.2
          simp [Finsupp.sub_apply] at h1
          omega
        have h1eq : mb.1 + Finsupp.single (⟨k, hk⟩ : EvenIdx[d]) 1 = mb'.1 := by
          ext i
          by_cases hi : i = ⟨k, hk⟩
          · subst hi
            simp [hval]
          · have h2 := congrArg (fun f : EvenIdx[d] →₀ ℕ => f i) hcond.2
            simp [Finsupp.sub_apply, Finsupp.single_apply, hi] at h2
            simp [Finsupp.add_apply, Finsupp.single_apply, hi, h2]
        exact Prod.ext h1eq.symm hcond.1.symm
      rw [hzero]
      simp
    · rw [if_neg hcond]

/-- The odd-coordinate form of the basis coefficient of the bulk derivative. -/
theorem bulkBasis_repr_bulkSuperPDerivative_odd_shift
    (d : Pos → ℕ) (k : Pos) (hk : Odd (d k))
    (mb mb' : BulkIndex[d]) :
    BulkBasis[d].repr (bulkSuperPDerivative d k (BulkBasis[d] mb')) mb =
      if (⟨k, hk⟩ : OddIdx[d]) ∈ mb.2 then 0
      else if mb' = (mb.1, insert (⟨k, hk⟩ : OddIdx[d]) mb.2) then
        ((-1 : ℂ) ^ (mb.2.filter (fun a => a.val < k)).card)
      else 0 := by
  rw [bulkBasis_repr_bulkSuperPDerivative_odd d k hk mb mb']
  by_cases hmem : (⟨k, hk⟩ : OddIdx[d]) ∈ mb.2
  · rw [if_pos hmem]
    by_cases hcond : mb.1 = mb'.1 ∧
        mb.2 = @Finset.erase OddIdx[d] LinearOrder.toDecidableEq mb'.2 ⟨k, hk⟩ ∧
        (⟨k, hk⟩ : OddIdx[d]) ∈ mb'.2
    · rw [if_pos hcond]
      exfalso
      have hknot : (⟨k, hk⟩ : OddIdx[d]) ∉
          @Finset.erase OddIdx[d] LinearOrder.toDecidableEq mb'.2 ⟨k, hk⟩ := by
        simp [Finset.mem_erase]
      rw [← hcond.2.1] at hknot
      exact hknot hmem
    · rw [if_neg hcond]
  · rw [if_neg hmem]
    by_cases h : mb' = (mb.1, insert (⟨k, hk⟩ : OddIdx[d]) mb.2)
    · rw [if_pos h]
      subst h
      have herase : @Finset.erase OddIdx[d] LinearOrder.toDecidableEq
          (insert (⟨k, hk⟩ : OddIdx[d]) mb.2) ⟨k, hk⟩ = mb.2 := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hne, hmem'⟩
          rcases hmem' with h1 | h2
          · exact absurd h1 hne
          · exact h2
        · intro ha
          exact ⟨fun hne => hmem (hne ▸ ha), Or.inr ha⟩
      have hcond : mb.1 = mb.1 ∧
          mb.2 = @Finset.erase OddIdx[d] LinearOrder.toDecidableEq
            (insert (⟨k, hk⟩ : OddIdx[d]) mb.2) ⟨k, hk⟩ ∧
          (⟨k, hk⟩ : OddIdx[d]) ∈ insert (⟨k, hk⟩ : OddIdx[d]) mb.2 := by
        refine ⟨rfl, herase.symm, Finset.mem_insert_self _ _⟩
      rw [if_pos hcond]
      congr 1
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | ha, halt⟩
        · exact absurd halt (lt_irrefl _)
        · exact ⟨ha, halt⟩
      · rintro ⟨ha, halt⟩
        exact ⟨Or.inr ha, halt⟩
    · rw [if_neg h]
      by_cases hcond : mb.1 = mb'.1 ∧
          mb.2 = @Finset.erase OddIdx[d] LinearOrder.toDecidableEq mb'.2 ⟨k, hk⟩ ∧
          (⟨k, hk⟩ : OddIdx[d]) ∈ mb'.2
      · rw [if_pos hcond]
        exfalso
        apply h
        refine Prod.ext hcond.1.symm ?_
        show mb'.2 = insert (⟨k, hk⟩ : OddIdx[d]) mb.2
        rw [hcond.2.1]
        ext a
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · intro ha
          by_cases hka : a = ⟨k, hk⟩
          · exact Or.inl hka
          · exact Or.inr ⟨hka, ha⟩
        · rintro (rfl | ⟨_, ha⟩)
          · exact hcond.2.2
          · exact ha
      · rw [if_neg hcond]

/-- Coefficient formula for a left bulk derivative on a presented Laurent cone-and-bulk
completion. -/
theorem coneBulkCoefficient_bulkDerivative_eq
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      C inferInstance degC wt d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (A : AlgCat.{0} ℂ) (τ : TopologicalSpace A) (z a : A) (Q : C → A)
      (b : {k : ℕ // 0 < k} → A)
      (_ : LaurentConeBulkCoordinatesOn degA laur C degC wt d data A τ z a Q b)
      (ops : LaurentConeBulkOperators A C d z a Q b)
      (h : A = coneBulkCompletedAlgebra data)
      (k : {k : ℕ // 0 < k}) (c : C) (mb : BulkIndex[d]) (x : A),
      coneBulkCoefficient data c mb ((CategoryTheory.eqToIso h).toAlgEquiv (ops.bulkDerivative k x)) =
        if hk : Even (d k) then
          ((mb.1 ⟨k, hk⟩ : ℕ) + 1 : ℂ) •
            coneBulkCoefficient data c (mb.1 + Finsupp.single ⟨k, hk⟩ 1, mb.2)
              ((CategoryTheory.eqToIso h).toAlgEquiv x)
        else
          if (⟨k, Nat.not_even_iff_odd.mp hk⟩ : OddIdx[d]) ∈ mb.2 then 0
          else
            ((-1 : ℂ) ^ (mb.2.filter (fun a => a.val < k)).card) •
              coneBulkCoefficient data c
                (mb.1, insert (⟨k, Nat.not_even_iff_odd.mp hk⟩ : OddIdx[d]) mb.2)
                ((CategoryTheory.eqToIso h).toAlgEquiv x) := by
  intro A τ z a Q b hc ops h
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  obtain ⟨hA, hτ, hz', ha', hQ', hb'⟩ := hc
  subst hA
  have hτ' := eq_of_heq hτ
  have hz'' := eq_of_heq hz'
  have ha'' := eq_of_heq ha'
  have hQ'' := eq_of_heq hQ'
  have hb'' := eq_of_heq hb'
  subst hτ' hz'' ha'' hQ'' hb''
  letI : TopologicalSpace (↑(degreewiseBulkCoordinateCompletion data.quotData)) :=
    degreewiseCompletionTopology data.quotData
  have he : ∀ y, (CategoryTheory.eqToIso h).toAlgEquiv y = y := fun _ => rfl
  let canon := degreewiseCompletionCanonicalMap data.quotData
  let G := laurentConeBulkGenerators degA laur C degC wt d data
  intro k c mb x
  simp only [he]
  let TargetFun : (↑(degreewiseBulkCoordinateCompletion data.quotData) : Type) → laur.1 :=
    fun y =>
      if hk : Even (d k) then
        ((mb.1 ⟨k, hk⟩ : ℕ) + 1 : ℂ) •
          coneBulkCoefficient data c (mb.1 + Finsupp.single ⟨k, hk⟩ 1, mb.2) y
      else
        if (⟨k, Nat.not_even_iff_odd.mp hk⟩ : OddIdx[d]) ∈ mb.2 then 0
        else
          ((-1 : ℂ) ^ (mb.2.filter (fun a => a.val < k)).card) •
            coneBulkCoefficient data c
              (mb.1, insert (⟨k, Nat.not_even_iff_odd.mp hk⟩ : OddIdx[d]) mb.2) y
  have hTargetFun_add : ∀ u v,
      TargetFun (u + v) = TargetFun u + TargetFun v := by
    intro u v
    by_cases hk : Even (d k)
    · simp only [TargetFun, dif_pos hk, map_add, smul_add]
    · have hko : Odd (d k) := Nat.not_even_iff_odd.mp hk
      by_cases hmem : (⟨k, hko⟩ : OddIdx[d]) ∈ mb.2
      · simp only [TargetFun, dif_neg hk, if_pos hmem, add_zero]
      · simp only [TargetFun, dif_neg hk, if_neg hmem, map_add, smul_add]
  have hTargetFun_smul : ∀ (c0 : ℂ) u,
      TargetFun (c0 • u) = c0 • TargetFun u := by
    intro c0 u
    by_cases hk : Even (d k)
    · simp only [TargetFun, dif_pos hk, map_smul, smul_smul]
      rw [mul_comm]
    · have hko : Odd (d k) := Nat.not_even_iff_odd.mp hk
      by_cases hmem : (⟨k, hko⟩ : OddIdx[d]) ∈ mb.2
      · simp only [TargetFun, dif_neg hk, if_pos hmem, smul_zero]
      · simp only [TargetFun, dif_neg hk, if_neg hmem, map_smul, smul_smul]
        rw [mul_comm]
  let TargetLin : (↑(degreewiseBulkCoordinateCompletion data.quotData) : Type) →ₗ[ℂ] laur.1 :=
    { toFun := TargetFun
      map_add' := hTargetFun_add
      map_smul' := hTargetFun_smul }
  have hs_raw : ∀ (l : Pos) (f : laur.1),
      ops.bulkDerivative l (canon ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)) = 0 := by
    intro l f
    rw [← laurentConeBulkScalar_apply degA laur C degC wt d data f]
    exact bulkDerivative_canonicalScalar_eq_zero degA hdegA laur C degC wt d data ops l f
  have hs_scalar : ∀ (l : Pos) (f : laur.1),
      ops.bulkDerivative l (laurentConeBulkScalar degA laur C degC wt d data f) = 0 := by
    intro l f
    rw [laurentConeBulkScalar_apply]
    exact hs_raw l f
  let : TopologicalSpace laur.1 := ⊥
  have : DiscreteTopology laur.1 := ⟨rfl⟩
  have hcoef_all : ∀ mb' : BulkIndex[d], Continuous (coneBulkCoefficient data c mb') := by
    intro mb'
    have hc0 := degreewiseCompletionLevelLift_continuous data.quotData _ _
      (coneTensorCoefficient_eq_zero_of_mem data c mb')
    exact (funext fun y => coneBulkCoefficient_eq_levelLift data c mb' y) ▸ hc0
  have hcoef : Continuous (coneBulkCoefficient data c mb) := hcoef_all mb
  have hdense : DenseRange canon := (degreewiseCompletionDenseRange data.quotData).2
  have hD_one : ops.bulkDerivative k 1 = 0 := by
    have h1 := ops.bulkDerivative_mul k
      (1 : ↑(degreewiseBulkCoordinateCompletion data.quotData)) 1
    have hif : (if Odd (d k) then ops.parity (1 : ↑(degreewiseBulkCoordinateCompletion data.quotData))
        else 1) = 1 := by
      split_ifs <;> simp
    simp only [mul_one] at h1
    rw [hif, one_mul] at h1
    have h2 : ops.bulkDerivative k 1 + 0 = ops.bulkDerivative k 1 + ops.bulkDerivative k 1 :=
      (add_zero _).trans h1
    exact (add_left_cancel h2).symm
  let genRaw : Pos → Raw[laur.1, C, d] := fun l =>
    (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] natBulkGenerator ℂ d l)
  let wordRaw : List Pos → Raw[laur.1, C, d] := fun L =>
    (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
      (L.map (natBulkGenerator ℂ d)).prod)
  have hgenRaw_eq : ∀ l, canon (genRaw l) = G.2.2.2 l := fun l =>
    (laurentConeBulkGenerators_bulk degA laur C degC wt d data l).symm
  have hpar_gen : ∀ l : Pos,
      natBulkSuperParityMap ℂ d (natBulkGenerator ℂ d l) =
        (-1 : ℂ) ^ (d l) • natBulkGenerator ℂ d l := by
    intro l
    by_cases hl : Even (d l)
    · rw [natBulkGenerator_of_even ℂ d l hl, natBulkSuperParityMap_tmul]
      have h1 : CliffordAlgebra.involute
          (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ)) = 1 := map_one _
      rw [h1, Even.neg_one_pow hl, one_smul]
    · have hlo : Odd (d l) := Nat.not_even_iff_odd.mp hl
      rw [natBulkGenerator_of_odd ℂ d l hlo, natBulkSuperParityMap_tmul]
      have hι : CliffordAlgebra.involute
          (ExteriorAlgebra.ι ℂ (Finsupp.single (⟨l, hlo⟩ : OddIdx[d]) (1 : ℂ))) =
          - ExteriorAlgebra.ι ℂ (Finsupp.single (⟨l, hlo⟩ : OddIdx[d]) (1 : ℂ)) := by
        exact CliffordAlgebra.involute_ι (Q := (0 : QuadraticForm ℂ (OddIdx[d] →₀ ℂ)))
          (Finsupp.single (⟨l, hlo⟩ : OddIdx[d]) (1 : ℂ))
      rw [hι, TensorProduct.tmul_neg, Odd.neg_one_pow hlo]
      exact (neg_one_smul ℂ ((1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
        ExteriorAlgebra.ι ℂ (Finsupp.single (⟨l, hlo⟩ : OddIdx[d]) (1 : ℂ)))).symm
  have hD_word : ∀ L : List Pos,
      ops.bulkDerivative k (canon (wordRaw L)) =
        canon (rawConeBulkDerivative laur.1 C d k (wordRaw L)) := by
    intro L
    induction L with
    | nil =>
      have hword : wordRaw [] =
          (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[d])) := by
        simp [wordRaw]
      rw [hword]
      have hleft : ops.bulkDerivative k
          (canon (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[d]))) = 0 := by
        have hone : (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            (1 : BulkPoly[d])) = (1 : Raw[laur.1, C, d]) := rfl
        have hc1 : canon (1 : Raw[laur.1, C, d]) = 1 := by
          exact (degreewiseCompletionCanonicalMap data.quotData).map_one
        rw [hone, hc1, hD_one]
      rw [hleft, rawConeBulkDerivative_kill, map_zero]
    | cons l L ih =>
      have hword : wordRaw (l :: L) = genRaw l * wordRaw L := by
        simp only [wordRaw, genRaw, List.map_cons, List.prod_cons]
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
        simp
      have hparRaw : TensorProduct.map
          (LinearMap.id : (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) →ₗ[ℂ] _)
          (natBulkSuperParityMap ℂ d) (genRaw l) =
          (-1 : ℂ) ^ (d l) • genRaw l := by
        simp only [genRaw, TensorProduct.map_tmul, LinearMap.id_apply, hpar_gen l]
        rw [TensorProduct.tmul_smul]
      have hgenD : ops.bulkDerivative k (canon (genRaw l)) =
          (if k = l then (1 : ↑(degreewiseBulkCoordinateCompletion data.quotData)) else 0) := by
        rw [hgenRaw_eq, ops.bulkDerivative_b]
      have hgenRaw_if : canon (if k = l then (1 : Raw[laur.1, C, d]) else 0) =
          (if k = l then (1 : ↑(degreewiseBulkCoordinateCompletion data.quotData)) else 0) := by
        by_cases hkl : k = l
        · rw [if_pos hkl, if_pos hkl, show canon (1 : Raw[laur.1, C, d]) = 1 from
            (degreewiseCompletionCanonicalMap data.quotData).map_one]
        · rw [if_neg hkl, if_neg hkl, show canon (0 : Raw[laur.1, C, d]) = 0 from
            (degreewiseCompletionCanonicalMap data.quotData).map_zero]
      have hgen_eq_if : canon (if Odd (d k) then TensorProduct.map
          (LinearMap.id : (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) →ₗ[ℂ] _)
          (natBulkSuperParityMap ℂ d) (genRaw l) else genRaw l) =
          (if Odd (d k) then
            ops.parity (canon (genRaw l))
          else canon (genRaw l)) := by
        by_cases hodd : Odd (d k)
        · rw [if_pos hodd, if_pos hodd, hparRaw, map_smul]
          have hpb : ops.parity (canon (genRaw l)) = (-1 : ℂ) ^ (d l) • canon (genRaw l) := by
            rw [hgenRaw_eq, ops.parity_b]
          rw [hpb]
        · rw [if_neg hodd, if_neg hodd]
      rw [hword, map_mul, ops.bulkDerivative_mul, ih, rawConeBulkDerivative_mul,
        rawConeBulkDerivative_gen, map_add, map_mul, map_mul, hgenRaw_if, hgen_eq_if, hgenD]
  have hD_basis : ∀ (mb' : BulkIndex[d]),
      ops.bulkDerivative k (canon
        (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] BulkBasis[d] mb')) =
      canon (rawConeBulkDerivative laur.1 C d k
        (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] BulkBasis[d] mb')) := by
    intro mb'
    obtain ⟨L, hL⟩ := exists_word_bulkBasis d mb'
    have hword : wordRaw L =
        (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] BulkBasis[d] mb') := by
      simp only [wordRaw]
      rw [hL]
    rw [← hword]
    exact hD_word L
  have hcanon_basis_coeff : ∀ (f : laur.1) (c' : C) (mb' : BulkIndex[d]) (c0 : C)
      (mb0 : BulkIndex[d]),
      coneBulkCoefficient data c0 mb0 (canon
        (((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' (1 : ℂ)) ⊗ₜ[ℂ] BulkBasis[d] mb'))) =
        if mb0 = mb' then (if c' = c0 then f else 0) else 0 := by
    intro f c' mb' c0 mb0
    rw [finiteConeBulkCoefficientCanonical data c0 mb0, coneTensorCoefficient_tmul]
    have hrepr : BulkBasis[d].repr (BulkBasis[d] mb') mb0 =
        if mb0 = mb' then 1 else 0 := by
      rw [Module.Basis.repr_self]
      by_cases h : mb0 = mb'
      · rw [if_pos h]
        simp [Finsupp.single_apply, h]
      · rw [if_neg h]
        have h' : mb' ≠ mb0 := Ne.symm h
        simp [Finsupp.single_apply, h']
    have hc : (AddMonoidAlgebra.single c' (1 : ℂ) : AddMonoidAlgebra ℂ C).coeff c0 =
        if c' = c0 then 1 else 0 := by
      by_cases h : c' = c0
      · subst h
        simp
      · rw [if_neg h]
        simp [h]
    rw [hrepr, hc]
    by_cases hmb : mb0 = mb' <;> by_cases hc' : c' = c0 <;> simp [hmb, hc', smul_smul]
  have hbase : ∀ (f : laur.1) (c' : C) (mb' : BulkIndex[d]),
      coneBulkCoefficient data c mb (ops.bulkDerivative k (canon
        (((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' (1 : ℂ)) ⊗ₜ[ℂ] BulkBasis[d] mb')))) =
      TargetFun (canon (((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' (1 : ℂ)) ⊗ₜ[ℂ]
        BulkBasis[d] mb'))) := by
    intro f c' mb'
    let sf := laurentConeBulkScalar degA laur C degC wt d data f
    let Qc' := G.2.2.1 c'
    let y := canon (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] BulkBasis[d] mb')
    have hx0 : canon (((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)) = sf :=
      (laurentConeBulkScalar_apply degA laur C degC wt d data f).symm
    have hQ0 : canon ((((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c' (1 : ℂ)) ⊗ₜ[ℂ] 1)) = Qc' :=
      (laurentConeBulkGenerators_curve degA laur C degC wt d data c').symm
    have hfact : canon (((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' (1 : ℂ)) ⊗ₜ[ℂ] BulkBasis[d] mb')) =
        sf * Qc' * y := by
      have hp : ((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' (1 : ℂ)) ⊗ₜ[ℂ] BulkBasis[d] mb') =
          (((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1) *
            ((((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c' (1 : ℂ)) ⊗ₜ[ℂ] 1) *
              (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] BulkBasis[d] mb'))) := by
        simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rw [hp, map_mul, map_mul, hx0, hQ0, mul_assoc]
    have hp_sf : ops.parity sf = sf :=
      parity_eq_self_of_bulkDerivative_eq_zero ops sf (fun l => hs_scalar l f)
    have hp_Q : ops.parity (Qc') = Qc' := by
      change ops.parity (G.2.2.1 c') = G.2.2.1 c'
      exact ops.parity_Q c'
    have hx0D : ops.bulkDerivative k (sf * Qc') = 0 := by
      have h1 : ops.bulkDerivative k sf = 0 := hs_scalar k f
      have h2 : ops.bulkDerivative k Qc' = 0 := ops.bulkDerivative_Q k c'
      rw [ops.bulkDerivative_mul, h1, h2, zero_mul, mul_zero, add_zero]
    have hx0par : ops.parity (sf * Qc') = sf * Qc' := by
      rw [map_mul, hp_sf, hp_Q]
    have hDeriv : ops.bulkDerivative k (canon
        (((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' (1 : ℂ)) ⊗ₜ[ℂ] BulkBasis[d] mb'))) =
        sf * Qc' * canon (rawConeBulkDerivative laur.1 C d k
          (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] BulkBasis[d] mb')) := by
      rw [hfact, ops.bulkDerivative_mul]
      have hif : (if Odd (d k) then ops.parity (sf * Qc') else sf * Qc') = sf * Qc' := by
        split_ifs with hodd
        · exact hx0par
        · rfl
      rw [hx0D, zero_mul, zero_add, hif, hD_basis mb', mul_assoc]
    rw [hDeriv]
    have hrawq : rawConeBulkDerivative laur.1 C d k
        (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] BulkBasis[d] mb') =
        (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
          bulkSuperPDerivative d k (BulkBasis[d] mb')) := by
      rw [rawConeBulkDerivative_eq_map]
      simp [TensorProduct.map_tmul]
    rw [hrawq]
    have hmulcanon : sf * Qc' * canon
        (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
          bulkSuperPDerivative d k (BulkBasis[d] mb')) =
        canon (((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' (1 : ℂ)) ⊗ₜ[ℂ]
          bulkSuperPDerivative d k (BulkBasis[d] mb'))) := by
      have hp : sf * Qc' = canon
          (((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' (1 : ℂ)) ⊗ₜ[ℂ] 1)) := by
        rw [← hx0, ← hQ0, ← map_mul]
        congr 1
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hp, ← map_mul]
      congr 1
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [hmulcanon, finiteConeBulkCoefficientCanonical,
      coneTensorCoefficient_bulkSuperPDerivative_basis]
    have htarget : TargetFun (canon
        (((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' (1 : ℂ)) ⊗ₜ[ℂ] BulkBasis[d] mb'))) =
        (BulkBasis[d].repr (bulkSuperPDerivative d k (BulkBasis[d] mb')) mb) •
          (if c' = c then f else 0) := by
      by_cases hk : Even (d k)
      · simp only [TargetFun, dif_pos hk]
        rw [hcanon_basis_coeff f c' mb' c
          (mb.1 + Finsupp.single (⟨k, hk⟩ : EvenIdx[d]) 1, mb.2)]
        rw [bulkBasis_repr_bulkSuperPDerivative_even_shift d k hk]
        by_cases h : mb' = (mb.1 + Finsupp.single (⟨k, hk⟩ : EvenIdx[d]) 1, mb.2)
        · have h' : (mb.1 + Finsupp.single (⟨k, hk⟩ : EvenIdx[d]) 1, mb.2) = mb' := h.symm
          rw [if_pos h', if_pos h]
        · have h' : (mb.1 + Finsupp.single (⟨k, hk⟩ : EvenIdx[d]) 1, mb.2) ≠ mb' :=
            fun e => h e.symm
          rw [if_neg h', if_neg h, smul_zero, zero_smul]
      · simp only [TargetFun, dif_neg hk]
        have hko : Odd (d k) := Nat.not_even_iff_odd.mp hk
        by_cases hmem : (⟨k, hko⟩ : OddIdx[d]) ∈ mb.2
        · simp only [if_pos hmem]
          rw [bulkBasis_repr_bulkSuperPDerivative_odd_shift d k hko mb mb', if_pos hmem]
          simp
        · simp only [if_neg hmem]
          rw [bulkBasis_repr_bulkSuperPDerivative_odd_shift d k hko mb mb', if_neg hmem]
          rw [hcanon_basis_coeff f c' mb' c
            (mb.1, insert (⟨k, hko⟩ : OddIdx[d]) mb.2)]
          by_cases h : mb' = (mb.1, insert (⟨k, hko⟩ : OddIdx[d]) mb.2)
          · have h' : (mb.1, insert (⟨k, hko⟩ : OddIdx[d]) mb.2) = mb' := h.symm
            rw [if_pos h', if_pos h]
          · have h' : (mb.1, insert (⟨k, hko⟩ : OddIdx[d]) mb.2) ≠ mb' :=
              fun e => h e.symm
            rw [if_neg h', if_neg h, zero_smul, smul_zero]
    rw [← htarget]
  have hcont1 : Continuous (fun y : ↑(degreewiseBulkCoordinateCompletion data.quotData) =>
      coneBulkCoefficient data c mb (ops.bulkDerivative k y)) :=
    hcoef.comp (ops.bulkDerivative_continuous k)
  have hcont2 : Continuous TargetFun := by
    by_cases hk : Even (d k)
    · have hEq : TargetFun = fun y =>
          (((mb.1 ⟨k, hk⟩ : ℕ) + 1 : ℂ) •
            coneBulkCoefficient data c (mb.1 + Finsupp.single ⟨k, hk⟩ 1, mb.2) y) := by
        funext y
        simp only [TargetFun, dif_pos hk]
      rw [hEq]
      exact (continuous_of_discreteTopology (f := fun z : laur.1 =>
        (((mb.1 ⟨k, hk⟩ : ℕ) + 1 : ℂ) • z))).comp (hcoef_all _)
    · have hko : Odd (d k) := Nat.not_even_iff_odd.mp hk
      by_cases hmem : (⟨k, hko⟩ : OddIdx[d]) ∈ mb.2
      · have hEq : TargetFun = fun _ => (0 : laur.1) := by
          funext y
          simp only [TargetFun, dif_neg hk, if_pos hmem]
        rw [hEq]
        exact continuous_const
      · have hEq : TargetFun = fun y =>
            ((-1 : ℂ) ^ (mb.2.filter (fun a => a.val < k)).card) •
              coneBulkCoefficient data c
                (mb.1, insert (⟨k, hko⟩ : OddIdx[d]) mb.2) y := by
          funext y
          simp only [TargetFun, dif_neg hk, if_neg hmem]
        rw [hEq]
        exact (continuous_of_discreteTopology (f := fun z : laur.1 =>
          ((-1 : ℂ) ^ (mb.2.filter (fun a => a.val < k)).card) • z)).comp (hcoef_all _)
  have hraw : ∀ p : Raw[laur.1, C, d],
      coneBulkCoefficient data c mb (ops.bulkDerivative k (canon p)) = TargetFun (canon p) := by
    let L : Raw[laur.1, C, d] →ₗ[ℂ] laur.1 :=
      (coneBulkCoefficient data c mb).comp ((ops.bulkDerivative k).comp canon.toLinearMap)
    let R : Raw[laur.1, C, d] →ₗ[ℂ] laur.1 := TargetLin.comp canon.toLinearMap
    let canonLin : Raw[laur.1, C, d] →ₗ[ℂ]
        ↑(degreewiseBulkCoordinateCompletion data.quotData) :=
      { toFun := fun p => canon p
        map_add' := fun x y => map_add canon x y
        map_smul' := fun c x => map_smul canon c x }
    have hLR : L = R := by
      refine TensorProduct.ext (LinearMap.ext fun u => (BulkBasis[d]).ext fun mb' => ?_)
      induction u using TensorProduct.inductionOn with
      | add u v hu hv =>
        simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul]
        rw [hu, hv]
      | tmul f a =>
        induction a using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add a₁ a₂ h₁ h₂ =>
          change L (((f ⊗ₜ[ℂ] (a₁ + a₂)) ⊗ₜ[ℂ] BulkBasis[d] mb')) =
            R (((f ⊗ₜ[ℂ] (a₁ + a₂)) ⊗ₜ[ℂ] BulkBasis[d] mb'))
          have hsplit : ((f ⊗ₜ[ℂ] (a₁ + a₂)) ⊗ₜ[ℂ] BulkBasis[d] mb') =
              ((f ⊗ₜ[ℂ] a₁) ⊗ₜ[ℂ] BulkBasis[d] mb') +
                ((f ⊗ₜ[ℂ] a₂) ⊗ₜ[ℂ] BulkBasis[d] mb') := by
            rw [TensorProduct.tmul_add, TensorProduct.add_tmul]
          rw [hsplit, map_add, map_add]
          exact congrArg₂ (· + ·) h₁ h₂
        | single c' r =>
          change L (((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' r) ⊗ₜ[ℂ]
              BulkBasis[d] mb')) =
            R (((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' r) ⊗ₜ[ℂ]
              BulkBasis[d] mb'))
          have hr : AddMonoidAlgebra.single c' r =
              r • AddMonoidAlgebra.single c' (1 : ℂ) := by simp
          have hEqRaw : ((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' r) ⊗ₜ[ℂ]
              BulkBasis[d] mb') =
              r • ((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' (1 : ℂ)) ⊗ₜ[ℂ]
                BulkBasis[d] mb') := by
            rw [hr, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
          rw [hEqRaw, map_smul, map_smul]
          congr 1
          change coneBulkCoefficient data c mb (ops.bulkDerivative k (canon
            (((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' (1 : ℂ)) ⊗ₜ[ℂ]
              BulkBasis[d] mb')))) =
            TargetFun (canon (((f ⊗ₜ[ℂ] AddMonoidAlgebra.single c' (1 : ℂ)) ⊗ₜ[ℂ]
              BulkBasis[d] mb')))
          rw [hbase f c' mb']
    intro p
    have h := LinearMap.congr_fun hLR p
    have hcanon : canon.toLinearMap p = canon p := rfl
    have hcanon2 : canon.toLinearMap p = canon p := rfl
    simpa only [L, R, LinearMap.comp_apply, TargetLin, LinearMap.coe_mk, AddHom.coe_mk,
      hcanon] using h
  have hEq := hdense.equalizer hcont1 hcont2 (funext hraw)
  exact congrFun hEq x

end HodgeAtoms
