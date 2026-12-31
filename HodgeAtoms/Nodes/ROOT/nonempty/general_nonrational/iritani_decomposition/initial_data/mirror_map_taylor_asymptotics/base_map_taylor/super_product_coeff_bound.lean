module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Multiset

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

variable {R : Type*} [CommRing R] {ι : Type*} {w : ι → ℤ}

/-- Even-coefficient extraction from the bulk super polynomial algebra to the exterior
algebra on the odd generators: extract the `e`-th even monomial coefficient. -/
def superEvenCoeffMap (R : Type*) [CommRing R] {ι : Type*} (w : ι → ℤ)
    (e : {α : ι // Even (w α)} →₀ ℕ) :
    BulkSuperPolynomialAlgebra R w →ₗ[R]
      ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R) :=
  (TensorProduct.lid R (ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R))).toLinearMap.comp
    ((MvPolynomial.lcoeff R e).rTensor (ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R)))

/-- `superEvenCoeffMap` applied is the `e`-th coefficient of the even factor, transported
along the left unitor. -/
theorem superEvenCoeffMap_apply {R : Type*} [CommRing R] {ι : Type*} (w : ι → ℤ)
    (e : {α : ι // Even (w α)} →₀ ℕ) (x : BulkSuperPolynomialAlgebra R w) :
    superEvenCoeffMap R w e x =
      (TensorProduct.lid R (ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R)))
        (((MvPolynomial.lcoeff R e).rTensor
          (ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R))) x) := by
  rfl

/-- A product of more linear forms in the bulk super polynomial algebra than the target
even monomial degree plus the number of odd generators has vanishing `e`-coefficient:
each form contributes one even or one odd generator, the even exponents must sum to `e`,
and the odd generators in a nonzero term are distinct. -/
theorem superProdCoeff_eq_zero_of_length_gt {R : Type*} [CommRing R] {ι J : Type*}
    {w : ι → ℤ} [LinearOrder {α : ι // Odd (w α)}] [Fintype {α : ι // Odd (w α)}]
    (L : J → BulkSuperPolynomialAlgebra R w)
    (hL : ∀ j, L j ∈ Submodule.span R (Set.range (bulkGenerator R w)))
    (ℓ : List J) (e : {α : ι // Even (w α)} →₀ ℕ)
    (hgt : e.sum (fun _ c => c) + Fintype.card {α : ι // Odd (w α)} < ℓ.length) :
    superEvenCoeffMap R w e ((ℓ.map L).prod) = 0 := by
  classical
  -- The exterior monomial basis and its singleton/empty values.
  have hExt0 : (Finsupp.basisSingleOne (R := R)
        (ι := {α : ι // Odd (w α)})).ExteriorAlgebra ∅ = 1 := by
    rw [ExteriorAlgebra.basis_apply_ofCard
      (Finsupp.basisSingleOne (R := R) (ι := {α : ι // Odd (w α)}))
      (s := (∅ : Finset {α : ι // Odd (w α)}))
      (show (∅ : Finset {α : ι // Odd (w α)}).card = 0 by simp)]
    simp [ExteriorAlgebra.ιMulti_family]
  have hExt1 : ∀ αo : {α : ι // Odd (w α)},
      (Finsupp.basisSingleOne (R := R) (ι := {α : ι // Odd (w α)})).ExteriorAlgebra {αo} =
        ExteriorAlgebra.ι R (Finsupp.single αo (1 : R)) := by
    intro αo
    rw [ExteriorAlgebra.basis_apply_ofCard
      (Finsupp.basisSingleOne (R := R) (ι := {α : ι // Odd (w α)}))
      (s := ({αo} : Finset {α : ι // Odd (w α)}))
      (show ({αo} : Finset {α : ι // Odd (w α)}).card = 1 by simp)]
    have hf0 : (Set.powersetCard.ofFinEmbEquiv.symm
        (Set.powersetCard.ofCard (s := ({αo} : Finset {α : ι // Odd (w α)})) (show ({αo} : Finset {α : ι // Odd (w α)}).card = 1 by simp))) 0 = αo := by
      have hmem : (Set.powersetCard.ofFinEmbEquiv.symm
          (Set.powersetCard.ofCard (s := ({αo} : Finset {α : ι // Odd (w α)})) (show ({αo} : Finset {α : ι // Odd (w α)}).card = 1 by simp))) 0 ∈
          ({αo} : Finset {α : ι // Odd (w α)}) := by
        have hr : (Set.powersetCard.ofFinEmbEquiv.symm
            (Set.powersetCard.ofCard (s := ({αo} : Finset {α : ι // Odd (w α)})) (show ({αo} : Finset {α : ι // Odd (w α)}).card = 1 by simp))) 0 ∈
            Set.range (Set.powersetCard.ofFinEmbEquiv.symm
              (Set.powersetCard.ofCard (s := ({αo} : Finset {α : ι // Odd (w α)})) (show ({αo} : Finset {α : ι // Odd (w α)}).card = 1 by simp))) := ⟨0, rfl⟩
        rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem] at hr
        exact hr
      exact Finset.mem_singleton.mp hmem
    simp [ExteriorAlgebra.ιMulti_family, hf0]
  -- Coefficient of an even generator times `y`.
  have hX : ∀ (β : {α : ι // Even (w α)}) (e : {α : ι // Even (w α)} →₀ ℕ)
      (y : BulkSuperPolynomialAlgebra R w),
      superEvenCoeffMap R w e ((MvPolynomial.X β ⊗ₜ[R]
        (1 : ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R))) * y) =
        if e β = 0 then 0 else superEvenCoeffMap R w (e - Finsupp.single β 1) y := by
    intro β e y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul p ω =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, superEvenCoeffMap_apply,
        superEvenCoeffMap_apply]
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, MvPolynomial.lcoeff_apply]
      by_cases he : e β = 0
      · rw [if_pos he, MvPolynomial.coeff_X_mul']
        simp [he]
      · rw [if_neg he, MvPolynomial.coeff_X_mul']
        simp [Finsupp.mem_support_iff.mpr he]
    | add x y hx hy =>
      simp only [mul_add, map_add, hx, hy]
      split_ifs <;> simp
  -- Coefficient of an odd generator times `y`.
  have hI : ∀ (αo : {α : ι // Odd (w α)}) (e : {α : ι // Even (w α)} →₀ ℕ)
      (y : BulkSuperPolynomialAlgebra R w),
      superEvenCoeffMap R w e (((1 : MvPolynomial {α : ι // Even (w α)} R) ⊗ₜ[R]
        ExteriorAlgebra.ι R (Finsupp.single αo (1 : R))) * y) =
        ExteriorAlgebra.ι R (Finsupp.single αo (1 : R)) * superEvenCoeffMap R w e y := by
    intro αo e y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul p ω =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, superEvenCoeffMap_apply,
        superEvenCoeffMap_apply]
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, MvPolynomial.lcoeff_apply,
        mul_smul_comm]
    | add x y hx hy => simp [mul_add, map_add, hx, hy, mul_add]
  -- Key homogeneous membership claim.
  have key : ∀ ℓ' : List J, (∀ j ∈ ℓ', L j ∈ Submodule.span R (Set.range (bulkGenerator R w))) →
      ∀ e : {α : ι // Even (w α)} →₀ ℕ,
        superEvenCoeffMap R w e ((ℓ'.map L).prod) ∈ Submodule.span R
          ((Finsupp.basisSingleOne (R := R)
            (ι := {α : ι // Odd (w α)})).ExteriorAlgebra ''
            {s : Finset {α : ι // Odd (w α)} | s.card + e.sum (fun _ c => c) = ℓ'.length}) := by
    intro ℓ'
    induction ℓ' with
    | nil =>
      intro _ e
      rw [List.map_nil, List.prod_nil, superEvenCoeffMap_apply]
      simp only [Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        MvPolynomial.lcoeff_apply, MvPolynomial.coeff_one]
      split_ifs with he
      · subst he
        simp only [one_smul]
        rw [← hExt0]
        apply Submodule.subset_span
        refine ⟨∅, ?_, rfl⟩
        simp
      · simp
    | cons j ℓ' ih =>
      intro hmem e
      have ih' := ih (fun j' hj' => hmem j' (List.mem_cons_of_mem j hj'))
      have hprod : ((j :: ℓ').map L).prod = L j * (ℓ'.map L).prod := by
        rw [List.map_cons, List.prod_cons]
      rw [hprod]
      -- One generator step.
      have hgen : ∀ α : ι,
          superEvenCoeffMap R w e ((bulkGenerator R w α) * (ℓ'.map L).prod) ∈
            Submodule.span R
              ((Finsupp.basisSingleOne (R := R)
                (ι := {α : ι // Odd (w α)})).ExteriorAlgebra ''
                {s : Finset {α : ι // Odd (w α)} |
                  s.card + e.sum (fun _ c => c) = (j :: ℓ').length}) := by
        intro α
        by_cases hα : Even (w α)
        · have hgen_eq : bulkGenerator R w α =
              (MvPolynomial.X ⟨α, hα⟩) ⊗ₜ[R]
                (1 : ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R)) := by
            simp [bulkGenerator, hα]
          rw [hgen_eq, hX]
          by_cases he : e ⟨α, hα⟩ = 0
          · rw [if_pos he]
            exact Submodule.zero_mem _
          · rw [if_neg he]
            have hsum : e.sum (fun _ c => c) =
                (e - Finsupp.single (⟨α, hα⟩ : {α : ι // Even (w α)}) 1).sum (fun _ c => c) + 1 := by
              have hdecomp : e = Finsupp.single (⟨α, hα⟩ : {α : ι // Even (w α)}) 1 + (e - Finsupp.single (⟨α, hα⟩ : {α : ι // Even (w α)}) 1) := by
                apply Finsupp.ext
                intro γ
                by_cases hγ : γ = ⟨α, hα⟩
                · subst hγ
                  simp [Finsupp.add_apply, Finsupp.tsub_apply]
                  omega
                · simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, hγ]
              conv_lhs => rw [hdecomp]
              rw [Finsupp.sum_add_index]
              · rw [Finsupp.sum_single_index (by rfl)]; omega
              · intro γ; simp
              · intro γ b c; simp [add_comm]
            have hset : {s : Finset {α : ι // Odd (w α)} |
                  s.card + (e - Finsupp.single (⟨α, hα⟩ : {α : ι // Even (w α)}) 1).sum (fun _ c => c) = ℓ'.length} =
                {s : Finset {α : ι // Odd (w α)} |
                  s.card + e.sum (fun _ c => c) = (j :: ℓ').length} := by
              ext s
              simp only [Set.mem_setOf_eq, List.length_cons]
              omega
            rw [← hset]
            exact ih' _
        · have hodd : Odd (w α) := Int.not_even_iff_odd.mp hα
          have hgen_eq : bulkGenerator R w α =
              (1 : MvPolynomial {α : ι // Even (w α)} R) ⊗ₜ[R]
                ExteriorAlgebra.ι R (Finsupp.single ⟨α, hodd⟩ (1 : R)) := by
            simp [bulkGenerator, hα]
          rw [hgen_eq, hI]
          refine Submodule.span_induction
            (p := fun x _ => ExteriorAlgebra.ι R (Finsupp.single ⟨α, hodd⟩ (1 : R)) * x ∈
              Submodule.span R
                ((Finsupp.basisSingleOne (R := R)
                  (ι := {α : ι // Odd (w α)})).ExteriorAlgebra ''
                  {s : Finset {α : ι // Odd (w α)} |
                    s.card + e.sum (fun _ c => c) = (j :: ℓ').length})) ?_ ?_ ?_ ?_ (ih' e)
          · intro s hs
            obtain ⟨t, ht, rfl⟩ := hs
            rw [← hExt1 ⟨α, hodd⟩]
            by_cases hdis : Disjoint ({⟨α, hodd⟩} : Finset {α : ι // Odd (w α)}) t
            · have hmul := ExteriorAlgebra.basis_mul_of_disjoint
                (Finsupp.basisSingleOne (R := R) (ι := {α : ι // Odd (w α)}))
                (s := (⟨{⟨α, hodd⟩}, by simp [Set.powersetCard.mem_iff]⟩ : Set.powersetCard {α : ι // Odd (w α)} 1)) (t := (⟨t, by
                  simp [Set.powersetCard.mem_iff]⟩ : Set.powersetCard {α : ι // Odd (w α)} t.card)) (by
                  simpa using hdis)
              rw [hmul]
              refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
              refine ⟨_, ?_, rfl⟩
              have ht1 : t.card + e.sum (fun _ c => c) = ℓ'.length := ht
              simp only [Set.mem_setOf_eq, List.length_cons]
              rw [Set.powersetCard.coe_disjUnion, Finset.card_disjUnion]
              simp only [Finset.card_singleton]
              omega
            · have hmul := ExteriorAlgebra.basis_mul_of_not_disjoint
                (Finsupp.basisSingleOne (R := R) (ι := {α : ι // Odd (w α)}))
                (s := (⟨{⟨α, hodd⟩}, by simp [Set.powersetCard.mem_iff]⟩ : Set.powersetCard {α : ι // Odd (w α)} 1)) (t := (⟨t, by
                  simp [Set.powersetCard.mem_iff]⟩ : Set.powersetCard {α : ι // Odd (w α)} t.card)) (by
                  simpa using hdis)
              rw [hmul]
              exact Submodule.zero_mem _
          · simp
          · intro x y _ _ hx hy
            rw [mul_add]
            exact Submodule.add_mem _ hx hy
          · intro a x _ hx
            rw [mul_smul_comm]
            exact Submodule.smul_mem _ a hx
      -- Induction on the span membership of `L j`.
      refine Submodule.span_induction
        (p := fun x _ => superEvenCoeffMap R w e (x * (ℓ'.map L).prod) ∈
          Submodule.span R
            ((Finsupp.basisSingleOne (R := R)
              (ι := {α : ι // Odd (w α)})).ExteriorAlgebra ''
              {s : Finset {α : ι // Odd (w α)} |
                s.card + e.sum (fun _ c => c) = (j :: ℓ').length})) ?_ ?_ ?_ ?_ (hmem j (by simp))
      · intro x hx
        obtain ⟨α, rfl⟩ := hx
        exact hgen α
      · simp
      · intro x y _ _ hx hy
        rw [add_mul, map_add]
        exact Submodule.add_mem _ hx hy
      · intro a x _ hx
        rw [smul_mul_assoc, map_smul]
        exact Submodule.smul_mem _ a hx
  -- From the key claim: the coefficient is zero when the length is too large.
  by_contra hπ
  have hmem := key ℓ (fun j _ => hL j) e
  by_cases hne : {s : Finset {α : ι // Odd (w α)} |
      s.card + e.sum (fun _ c => c) = ℓ.length}.Nonempty
  · obtain ⟨s, hs⟩ := hne
    have hcard : s.card ≤ Fintype.card {α : ι // Odd (w α)} := Finset.card_le_univ s
    simp only [Set.mem_setOf_eq] at hs
    omega
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne] at hmem
    simp only [Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hmem
    exact hπ hmem

/-- For a family of linear forms indexed by `J` with only finitely many nonzero forms,
the bulk monomials whose ordered product of forms has nonzero `e`-coefficient form a
finite set, for every fixed even multi-index `e`. -/
theorem superProdCoeff_finsupp_finite {R : Type*} [CommRing R] {ι J : Type*}
    {w : ι → ℤ} [LinearOrder J] [DecidableEq J]
    [LinearOrder {α : ι // Odd (w α)}] [Fintype {α : ι // Odd (w α)}]
    (L : J → BulkSuperPolynomialAlgebra R w)
    (hL : ∀ j, L j ∈ Submodule.span R (Set.range (bulkGenerator R w)))
    (hLfin : {j : J | L j ≠ 0}.Finite)
    (e : {α : ι // Even (w α)} →₀ ℕ) :
    {m : J →₀ ℕ | superEvenCoeffMap R w e
      (((m.toMultiset.sort (· ≤ ·)).map L).prod) ≠ 0}.Finite := by
  classical
  have hsub : {m : J →₀ ℕ | superEvenCoeffMap R w e
        (((m.toMultiset.sort (· ≤ ·)).map L).prod) ≠ 0} ⊆
      {m : J →₀ ℕ | (∀ j, m j ≠ 0 → L j ≠ 0) ∧
        m.sum (fun _ c => c) ≤ e.sum (fun _ c => c) + Fintype.card {α : ι // Odd (w α)}} := by
    intro m hm
    have hlen : ((m.toMultiset.sort (· ≤ ·)).map L).length = m.sum (fun _ c => c) := by
      simp only [List.length_map, Multiset.length_sort, Finsupp.card_toMultiset]
      rfl
    refine ⟨fun j hj hjL => ?_, ?_⟩
    · apply hm
      have hmem : L j ∈ ((m.toMultiset.sort (· ≤ ·)).map L) := by
        apply List.mem_map.mpr
        refine ⟨j, ?_, rfl⟩
        rw [Multiset.mem_sort, Finsupp.mem_toMultiset]
        exact Finsupp.mem_support_iff.mpr hj
      rw [hjL] at hmem
      rw [List.prod_eq_zero hmem]
      simp
    · by_contra hlt
      push_neg at hlt
      apply hm
      apply superProdCoeff_eq_zero_of_length_gt L hL (m.toMultiset.sort (· ≤ ·)) e
      rw [← List.length_map, hlen]
      exact hlt
  -- Finitely many monomials supported on a fixed finite set with bounded values.
  have hfin2 : {m : J →₀ ℕ | (∀ j, m j ≠ 0 → j ∈ hLfin.toFinset) ∧
      ∀ j, m j ≤ e.sum (fun _ c => c) + Fintype.card {α : ι // Odd (w α)}}.Finite := by
    have hinj : Function.Injective
        (fun m : {m : J →₀ ℕ // (∀ j, m j ≠ 0 → j ∈ hLfin.toFinset) ∧
            ∀ j, m j ≤ e.sum (fun _ c => c) + Fintype.card {α : ι // Odd (w α)}} =>
          fun j : hLfin.toFinset =>
            (⟨m.1 j.1, Nat.lt_succ_of_le (m.2.2 j.1)⟩ :
              Fin (e.sum (fun _ c => c) + Fintype.card {α : ι // Odd (w α)} + 1))) := by
      intro m₁ m₂ h
      apply Subtype.ext
      apply Finsupp.ext
      intro j
      by_cases hj : j ∈ hLfin.toFinset
      · have h2 := congrFun h ⟨j, hj⟩
        exact congrArg Fin.val h2
      · have h1 : m₁.1 j = 0 := by
          by_contra hc
          exact hj (m₁.2.1 j hc)
        have h2 : m₂.1 j = 0 := by
          by_contra hc
          exact hj (m₂.2.1 j hc)
        rw [h1, h2]
    exact Finite.of_injective _ hinj
  refine Set.Finite.subset hfin2 ?_
  intro m hm
  obtain ⟨h1, h2⟩ := hsub hm
  refine ⟨fun j hj => ?_, fun j => ?_⟩
  · exact (Set.Finite.mem_toFinset hLfin).mpr (h1 j hj)
  · calc m j ≤ m.sum (fun _ c => c) := by
          by_cases hj : m j = 0
          · simp [hj]
          · exact Finset.single_le_sum (fun i _ => Nat.zero_le (m i))
              (Finsupp.mem_support_iff.mpr hj)
      _ ≤ e.sum (fun _ c => c) + Fintype.card {α : ι // Odd (w α)} := h2

end HodgeAtoms
