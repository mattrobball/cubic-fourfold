module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.super_power_series_algebra.signed_coefficient_family
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.Basic.Complex.Basic
public section
open scoped TensorProduct
universe u_R u_J

/-- Products of truncations agree with the signed coefficient-family convolution. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.super_power_series_algebra.graded_completion_identification.completion_isomorphism.truncation_product_compatibility"]
theorem HodgeAtoms.gradedCompletionIdentification_truncationProductCompatibility
    {R : Type u_R} [CommRing R] [Algebra ℂ R]
    (𝒜 : ℤ → Submodule ℂ R) [GradedAlgebra 𝒜]
    {J : Type u_J} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (oddPieceZero : ∀ n : ℤ, Odd n → 𝒜 n = ⊥)
    (degreeParity : ∀ j : J, (d j : ZMod 2) = ε j) :
    let F := HodgeAtoms.signedCoefficientFamily 𝒜 d ε oddPieceZero degreeParity
    let Index := {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}
    let Coeff := fun w : ℤ => ∀ I : Index, 𝒜 (w - Finsupp.weight d I.1)
    let Ambient := R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
      ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))
    let e : Index → MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ) :=
      fun I => MvPolynomial.monomial (I.1.subtypeDomain fun j => ε j = 0) (1 : ℂ) ⊗ₜ
        (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // ε j = 1})).ExteriorAlgebra
          (Finset.univ.filter fun j : {j : J // ε j = 1} => I.1 j.1 = 1)
    let Aw : ℤ → Submodule ℂ Ambient := fun w =>
      Submodule.span ℂ {x | ∃ I : Index, ∃ r ∈ 𝒜 (w - Finsupp.weight d I.1), x = r ⊗ₜ e I}
    let FN : ℕ → Submodule ℂ Ambient := fun N =>
      Submodule.span ℂ {x | ∃ I : Index, N ≤ I.1.degree ∧ ∃ r : R, x = r ⊗ₜ e I}
    let Φ : ∀ w : ℤ, Coeff w → ∀ N : ℕ, Ambient ⧸ FN N :=
      fun w (a : Coeff w) N => Submodule.Quotient.mk (∑ I ∈ (Finset.Iic
        (Finsupp.equivFunOnFinite.symm fun _ : J => N)).filter (fun I => I.degree < N),
        if h : ∀ j, ε j = 1 → I j ≤ 1 then
          ((a ⟨I, h⟩ : R) ⊗ₜ e ⟨I, h⟩) else 0)
    ∀ (w v : ℤ) (a : Coeff w) (b : Coeff v) (N : ℕ)
      (x y : Ambient), x ∈ Aw w → y ∈ Aw v →
      Submodule.Quotient.mk x = Φ w a N →
      Submodule.Quotient.mk y = Φ v b N →
      Submodule.Quotient.mk (x * y) = Φ (w + v) (F.2.2.2.2.2 w v a b) N := by
  classical
  intro F Index Coeff Ambient e Aw FN Φ w v a b N x y hx hy hxΦ hyΦ
  let truncSet (n : ℕ) :=
    (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : J => n)).filter
      (fun I : J →₀ ℕ => I.degree < n)
  let truncTerm (t : ℤ) (c : Coeff t) (I : J →₀ ℕ) : Ambient :=
    if h : ∀ j, ε j = 1 → I j ≤ 1 then
      ((c ⟨I, h⟩ : R) ⊗ₜ[ℂ] e ⟨I, h⟩) else 0
  let truncSum (t : ℤ) (c : Coeff t) (n : ℕ) : Ambient :=
    ∑ I ∈ truncSet n, truncTerm t c I
  have hΦ (t : ℤ) (c : Coeff t) (n : ℕ) :
      Φ t c n = Submodule.Quotient.mk (p := FN n) (truncSum t c n) := rfl
  have hTruncMem (t : ℤ) (c : Coeff t) (n : ℕ) : truncSum t c n ∈ Aw t := by
    change truncSum t c n ∈ Submodule.span ℂ _
    dsimp only [truncSum, truncSet, truncTerm]
    apply Submodule.sum_mem
    intro I hI
    by_cases h : ∀ j, ε j = 1 → I j ≤ 1
    · simp only [dite_eq_left h]
      apply Submodule.subset_span
      exact ⟨⟨I, h⟩, (c ⟨I, h⟩ : R), (c ⟨I, h⟩).property, rfl⟩
    · simp only [dite_eq_right h]
      exact Submodule.zero_mem _
  have hRelX : x - truncSum w a N ∈ FN N := by
    have hEq : (Submodule.Quotient.mk (p := FN N) x : Ambient ⧸ FN N) =
        Submodule.Quotient.mk (p := FN N) (truncSum w a N) := by
      simpa only [hΦ] using hxΦ
    exact (Submodule.Quotient.eq (FN N)).1 hEq
  have hRelY : y - truncSum v b N ∈ FN N := by
    have hEq : (Submodule.Quotient.mk (p := FN N) y : Ambient ⧸ FN N) =
        Submodule.Quotient.mk (p := FN N) (truncSum v b N) := by
      simpa only [hΦ] using hyΦ
    exact (Submodule.Quotient.eq (FN N)).1 hEq
  let oddSet : Index → Finset {j : J // ε j = 1} := fun I =>
    Finset.univ.filter (fun j => I.1 j.1 = 1)
  have hdegadd (I L : Index) :
      (I.1 + L.1).degree = I.1.degree + L.1.degree := by
    rw [Finsupp.degree_eq_weight_one]
    exact map_add (Finsupp.weight (fun _ : J => (1 : ℕ))) I.1 L.1
  have hsubdom (I L : Index) :
      I.1.subtypeDomain (fun j => ε j = 0) + L.1.subtypeDomain (fun j => ε j = 0) =
        (I.1 + L.1).subtypeDomain (fun j => ε j = 0) := by
    symm
    exact Finsupp.subtypeDomain_add
  have hdisj (I L : Index) (hK : ∀ j, ε j = 1 → (I.1 + L.1) j ≤ 1) :
      Disjoint (oddSet I) (oddSet L) := by
    refine Finset.disjoint_left.mpr ?_
    intro j hjI hjL
    simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hjI hjL
    have hi := I.2 j.1 j.2
    have hl := L.2 j.1 j.2
    have hk := hK j.1 j.2
    simp only [Finsupp.add_apply] at hk
    omega
  have hUnion (I L : Index) (hK : ∀ j, ε j = 1 → (I.1 + L.1) j ≤ 1) :
      (oddSet I).disjUnion (oddSet L) (hdisj I L hK) =
        oddSet ⟨I.1 + L.1, hK⟩ := by
    ext j
    rw [Finset.mem_disjUnion]
    unfold oddSet
    simp only [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finsupp.add_apply]
    change (I.1 j.1 = 1 ∨ L.1 j.1 = 1) ↔ I.1 j.1 + L.1 j.1 = 1
    have hi := I.2 j.1 j.2
    have hl := L.2 j.1 j.2
    have hk := hK j.1 j.2
    simp only [Finsupp.add_apply] at hk
    constructor
    · rintro (hI | hL) <;> omega
    · intro hsum
      by_cases hI : I.1 j.1 = 1
      · exact Or.inl hI
      · right
        omega
  let oddSetCard (I : Index) :
      Set.powersetCard {j : J // ε j = 1} (oddSet I).card := ⟨oddSet I, rfl⟩
  have hdisjCard (I L : Index) (hK : ∀ j, ε j = 1 → (I.1 + L.1) j ≤ 1) :
      Disjoint (oddSetCard I).val (oddSetCard L).val := hdisj I L hK
  have hUnionCard (I L : Index) (hK : ∀ j, ε j = 1 → (I.1 + L.1) j ≤ 1) :
      (Set.powersetCard.disjUnion (hdisjCard I L hK)).val =
        oddSet ⟨I.1 + L.1, hK⟩ := by
    change (oddSet I).disjUnion (oddSet L) (hdisj I L hK) = _
    exact hUnion I L hK
  have hProdUnits (I L : Index) (hK : ∀ j, ε j = 1 → (I.1 + L.1) j ≤ 1) :
      e I * e L =
        (Set.powersetCard.permOfDisjoint (hdisjCard I L hK)).sign • e ⟨I.1 + L.1, hK⟩ := by
    let s := oddSet I
    let t := oddSet L
    let sCard := oddSetCard I
    let tCard := oddSetCard L
    let b := Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // ε j = 1})
    change ((MvPolynomial.monomial (I.1.subtypeDomain (fun j => ε j = 0)) (1 : ℂ)) ⊗ₜ[ℂ]
        b.ExteriorAlgebra s) *
      ((MvPolynomial.monomial (L.1.subtypeDomain (fun j => ε j = 0)) (1 : ℂ)) ⊗ₜ[ℂ]
        b.ExteriorAlgebra t) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, MvPolynomial.monomial_mul_monomial,
      ExteriorAlgebra.basis_mul_of_disjoint b sCard tCard (hdisjCard I L hK),
      TensorProduct.tmul_smul]
    rw [hsubdom, hUnionCard]
    simp [e, oddSet, b]
    rfl
  have hShuffle {m n : ℕ}
      (s : Set.powersetCard {j : J // ε j = 1} m)
      (t : Set.powersetCard {j : J // ε j = 1} n) (hd : Disjoint s.val t.val) :
      (Set.powersetCard.permOfDisjoint hd).sign =
        ∏ i : Fin m, ∏ j : Fin n,
          (if (Set.powersetCard.orderIsoOfFin t j).val <
            (Set.powersetCard.orderIsoOfFin s i).val then (-1 : ℤˣ) else 1) := by
    let p := Set.powersetCard.permOfDisjoint hd
    let u := Set.powersetCard.disjUnion hd
    let o := Set.powersetCard.orderIsoOfFin u
    have hleft (i : Fin m) : (o (p (Fin.castAdd n i))).val =
        (Set.powersetCard.orderIsoOfFin s i).val := by
      simp [o, p, u, Set.powersetCard.permOfDisjoint]
      exact congrArg Subtype.val (OrderIso.apply_symm_apply _ _)
    have hright (j : Fin n) : (o (p (Fin.natAdd m j))).val =
        (Set.powersetCard.orderIsoOfFin t j).val := by
      simp [o, p, u, Set.powersetCard.permOfDisjoint]
      exact congrArg Subtype.val (OrderIso.apply_symm_apply _ _)
    have hsign : p.sign = ∏ i : Fin (m + n), ∏ j : Fin (m + n),
        if i < j then (if p i < p j then (1 : ℤˣ) else -1) else 1 := by
      rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
      apply Finset.prod_congr rfl
      intro i hi
      rw [← Finset.prod_filter]
      congr 1
      ext j
      simp
    have hcmp (i j : Fin (m + n)) : p i < p j ↔ (o (p i)).val < (o (p j)).val := by
      exact (o.lt_iff_lt).symm
    have hll (i j : Fin m) : p (Fin.castAdd n i) < p (Fin.castAdd n j) ↔ i < j := by
      rw [hcmp, hleft, hleft]
      exact (Set.powersetCard.orderIsoOfFin s).lt_iff_lt
    have hrr (i j : Fin n) : p (Fin.natAdd m i) < p (Fin.natAdd m j) ↔ i < j := by
      rw [hcmp, hright, hright]
      exact (Set.powersetCard.orderIsoOfFin t).lt_iff_lt
    have hlr (i : Fin m) (j : Fin n) :
        p (Fin.castAdd n i) < p (Fin.natAdd m j) ↔
          (Set.powersetCard.orderIsoOfFin s i).val <
          (Set.powersetCard.orderIsoOfFin t j).val := by
      rw [hcmp, hleft, hright]
    rw [hsign, Fin.prod_univ_add]
    simp_rw [Fin.prod_univ_add, hll, hrr, hlr]
    have hll' (i j : Fin m) : Fin.castAdd n i < Fin.castAdd n j ↔ i < j := Iff.rfl
    have hrr' (i j : Fin n) : Fin.natAdd m i < Fin.natAdd m j ↔ i < j := by
      simp only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left]
    have hlr' (i : Fin m) (j : Fin n) : Fin.castAdd n i < Fin.natAdd m j := by
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
      omega
    have hrl' (i : Fin n) (j : Fin m) : ¬ Fin.natAdd m i < Fin.castAdd n j := by
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
      omega
    simp_rw [hll', hrr', hlr', hrl']
    simp only [ite_true, ite_false, Finset.prod_const_one, one_mul]
    have hdbl (P : Prop) [Decidable P] :
        (if P then (if P then (1 : ℤˣ) else -1) else 1) = 1 := by
      by_cases h : P <;> simp [h]
    simp_rw [hdbl]
    simp only [Finset.prod_const_one, one_mul, mul_one]
    apply Finset.prod_congr rfl
    intro i hi
    apply Finset.prod_congr rfl
    intro j hj
    have hne : (Set.powersetCard.orderIsoOfFin s i).val ≠
        (Set.powersetCard.orderIsoOfFin t j).val := by
      intro he
      exact Finset.disjoint_left.mp hd (Set.powersetCard.orderIsoOfFin s i).property
        (he.symm ▸ (Set.powersetCard.orderIsoOfFin t j).property)
    by_cases hlt : (Set.powersetCard.orderIsoOfFin s i).val <
        (Set.powersetCard.orderIsoOfFin t j).val
    · simp only [ite_eq_left hlt, ite_eq_right (not_lt_of_gt hlt)]
    · have hgt := (lt_or_gt_of_ne hne).resolve_left hlt
      simp only [ite_eq_right hlt, ite_eq_left hgt]
  have hShufflePow {m n : ℕ}
      (s : Set.powersetCard {j : J // ε j = 1} m)
      (t : Set.powersetCard {j : J // ε j = 1} n) (hd : Disjoint s.val t.val) :
      (Set.powersetCard.permOfDisjoint hd).sign = (-1 : ℤˣ) ^
        (∑ i : Fin m, ∑ j : Fin n,
          if (Set.powersetCard.orderIsoOfFin t j).val <
            (Set.powersetCard.orderIsoOfFin s i).val then 1 else 0) := by
    rw [hShuffle]
    symm
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i hi
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro j hj
    split_ifs <;> simp
  have hSumSupport (I : Index) (f : J → ℕ) :
      (∑ i : Fin (oddSet I).card,
        f (Set.powersetCard.orderIsoOfFin (oddSetCard I) i).val.val) =
      ∑ j : J, if ε j = 1 ∧ I.1 j = 1 then f j else 0 := by
    calc
      _ = ∑ j : ↥(oddSet I), f j.val.val := by
        exact Fintype.sum_equiv
          (Set.powersetCard.orderIsoOfFin (oddSetCard I)).toEquiv _ _ (fun _ => rfl)
      _ = ∑ j ∈ oddSet I, f j.val := by
        exact Finset.sum_coe_sort (oddSet I) (fun j => f j.val)
      _ = ∑ j : {j : J // ε j = 1}, if I.1 j.val = 1 then f j.val else 0 := by
        change (∑ j ∈ Finset.univ.filter (fun j : {j : J // ε j = 1} => I.1 j.val = 1), f j.val) = _
        rw [Finset.sum_filter]
      _ = _ := by
        symm
        calc
          _ = ∑ j ∈ Finset.univ.filter (fun j : J => ε j = 1),
              if I.1 j = 1 then f j else 0 := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro j hj
            by_cases h : ε j = 1 <;> simp only [h, false_and, true_and, ite_true, ite_false]
          _ = _ := by
            exact Finset.sum_subtype _ (by simp) _
  have hValBit (j : J) : (ε j).val = if ε j = 1 then 1 else 0 := by
    by_cases hj : ε j = 1
    · simp only [hj, ite_true, ZMod.val_one]
    · simp only [hj, ite_false]
      have hlt := (ε j).val_lt
      have hne : (ε j).val ≠ 1 := by
        exact fun h => hj ((ZMod.val_eq_one (by decide) (ε j)).mp h)
      omega
  have hIndicator (I : Index) (j : J) :
      (ε j).val * I.1 j = if ε j = 1 ∧ I.1 j = 1 then 1 else 0 := by
    rw [hValBit j]
    by_cases he : ε j = 1
    · have hle := I.2 j he
      by_cases hi : I.1 j = 1
      · simp only [he, hi, ite_true, true_and, one_mul]
      · have hi0 : I.1 j = 0 := by omega
        simp only [he, hi0, Nat.zero_ne_one, true_and, ite_true, ite_false, one_mul]
    · simp only [he, false_and, ite_false, zero_mul]
  have hCount (I L : Index) :
      (∑ i : Fin (oddSet I).card, ∑ j : Fin (oddSet L).card,
        if (Set.powersetCard.orderIsoOfFin (oddSetCard L) j).val <
          (Set.powersetCard.orderIsoOfFin (oddSetCard I) i).val then 1 else 0) =
      ∑ i : J, ∑ j : J,
        if j < i then (ε i).val * (ε j).val * I.1 i * L.1 j else 0 := by
    change (∑ i : Fin (oddSet I).card, ∑ j : Fin (oddSet L).card,
        if (Set.powersetCard.orderIsoOfFin (oddSetCard L) j).val.val <
          (Set.powersetCard.orderIsoOfFin (oddSetCard I) i).val.val then 1 else 0) = _
    rw [hSumSupport I (fun k => ∑ j : Fin (oddSet L).card,
      if (Set.powersetCard.orderIsoOfFin (oddSetCard L) j).val.val < k then 1 else 0)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hSumSupport L (fun j => if j < i then 1 else 0)]
    trans ∑ j : J, if ε i = 1 ∧ I.1 i = 1 then
      (if ε j = 1 ∧ L.1 j = 1 then (if j < i then 1 else 0) else 0) else 0
    · by_cases h : ε i = 1 ∧ I.1 i = 1
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h, Finset.sum_const_zero]
    · apply Finset.sum_congr rfl
      intro j hj
      have hmul : (ε i).val * (ε j).val * I.1 i * L.1 j =
          ((ε i).val * I.1 i) * ((ε j).val * L.1 j) := by ac_rfl
      rw [hmul, hIndicator I i, hIndicator L j]
      by_cases hI : ε i = 1 ∧ I.1 i = 1 <;>
        by_cases hL : ε j = 1 ∧ L.1 j = 1 <;>
        by_cases hji : j < i <;>
        simp [hI, hL, hji]
  have hSignAction (k : ℕ)
      (z : MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ)) :
      ((-1 : ℤˣ) ^ k) • z = (-1 : ℂ) ^ k • z := by
    change ((-1 : ℤ) ^ k) • z = _
    rw [← Int.cast_smul_eq_zsmul ℂ]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hProdSigned (I L : Index) (hK : ∀ j, ε j = 1 → (I.1 + L.1) j ≤ 1) :
      e I * e L = (-1 : ℂ) ^ (∑ i : J, ∑ j : J,
        if j < i then (ε i).val * (ε j).val * I.1 i * L.1 j else 0) •
          e ⟨I.1 + L.1, hK⟩ := by
    rw [hProdUnits I L hK, hShufflePow, hCount, hSignAction]
  have hProdZero (I L : Index) (hK : ¬ ∀ j, ε j = 1 → (I.1 + L.1) j ≤ 1) :
      e I * e L = 0 := by
    have hn : ¬ Disjoint (oddSet I) (oddSet L) := by
      intro hd
      apply hK
      intro j hj
      have hi := I.2 j hj
      have hl := L.2 j hj
      have hnot : ¬ (I.1 j = 1 ∧ L.1 j = 1) := by
        rintro ⟨hI, hL⟩
        exact Finset.disjoint_left.mp hd
          (by simp [oddSet, hI] : (⟨j, hj⟩ : {j : J // ε j = 1}) ∈ oddSet I)
          (by simp [oddSet, hL])
      simp only [Finsupp.add_apply]
      omega
    let b := Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // ε j = 1})
    change (_ ⊗ₜ[ℂ] b.ExteriorAlgebra (oddSet I)) *
      (_ ⊗ₜ[ℂ] b.ExteriorAlgebra (oddSet L)) = 0
    rw [Algebra.TensorProduct.tmul_mul_tmul,
      ExteriorAlgebra.basis_mul_of_not_disjoint b (oddSetCard I) (oddSetCard L) hn,
      TensorProduct.tmul_zero]
  have hMonoFN (I L : Index) (r s : R)
      (hhigh : N ≤ I.1.degree + L.1.degree) :
      ((r ⊗ₜ[ℂ] e I) * (s ⊗ₜ[ℂ] e L) : Ambient) ∈ FN N := by
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    by_cases hK : ∀ j, ε j = 1 → (I.1 + L.1) j ≤ 1
    · rw [hProdUnits I L hK, TensorProduct.tmul_smul]
      have hg : ((r * s) ⊗ₜ[ℂ] e ⟨I.1 + L.1, hK⟩ : Ambient) ∈ FN N := by
        apply Submodule.subset_span
        exact ⟨⟨I.1 + L.1, hK⟩, by simpa only [hdegadd] using hhigh, r * s, rfl⟩
      exact Submodule.smul_of_tower_mem _ _ hg
    · rw [hProdZero I L hK, TensorProduct.tmul_zero]
      exact Submodule.zero_mem _
  let : Ring Ambient := inferInstance
  have hFNMulAw (t : ℤ) (z q : Ambient) (hz : z ∈ FN N) (hq : q ∈ Aw t) :
      z * q ∈ FN N ∧ q * z ∈ FN N := by
    change z ∈ Submodule.span ℂ _ at hz
    change q ∈ Submodule.span ℂ _ at hq
    induction hz, hq using Submodule.span_induction₂ with
    | mem_mem z q hz hq =>
      obtain ⟨I, hI, r, rfl⟩ := hz
      obtain ⟨L, s, hs, rfl⟩ := hq
      exact ⟨hMonoFN I L r s (by omega), hMonoFN L I s r (by omega)⟩
    | zero_left q hq =>
      rw [zero_mul q, mul_zero q]
      exact ⟨(FN N).zero_mem, (FN N).zero_mem⟩
    | zero_right z hz =>
      rw [mul_zero z, zero_mul z]
      exact ⟨(FN N).zero_mem, (FN N).zero_mem⟩
    | add_left z₁ z₂ q hz₁ hz₂ hq h₁ h₂ =>
      constructor
      · rw [add_mul z₁ z₂ q]
        exact (FN N).add_mem h₁.1 h₂.1
      · rw [mul_add q z₁ z₂]
        exact (FN N).add_mem h₁.2 h₂.2
    | add_right z q₁ q₂ hz hq₁ hq₂ h₁ h₂ =>
      constructor
      · rw [mul_add z q₁ q₂]
        exact (FN N).add_mem h₁.1 h₂.1
      · rw [add_mul q₁ q₂ z]
        exact (FN N).add_mem h₁.2 h₂.2
    | smul_left c z q hz hq h =>
      constructor
      · simpa only [smul_mul_assoc] using (FN N).smul_mem c h.1
      · simpa only [mul_smul_comm] using (FN N).smul_mem c h.2
    | smul_right c z q hz hq h =>
      constructor
      · simpa only [mul_smul_comm] using (FN N).smul_mem c h.1
      · simpa only [smul_mul_assoc] using (FN N).smul_mem c h.2
  have hRepProduct :
      Submodule.Quotient.mk (p := FN N) (x * y) =
        Submodule.Quotient.mk (p := FN N) (truncSum w a N * truncSum v b N) := by
    apply (Submodule.Quotient.eq (FN N)).2
    have h₁ := (hFNMulAw v (x - truncSum w a N) y hRelX hy).1
    have h₂ := (hFNMulAw w (y - truncSum v b N) (truncSum w a N)
      hRelY (hTruncMem w a N)).2
    have hid : x * y - truncSum w a N * truncSum v b N =
        (x - truncSum w a N) * y + truncSum w a N * (y - truncSum v b N) := by
      rw [sub_mul x (truncSum w a N) y, mul_sub (truncSum w a N) y (truncSum v b N)]
      abel
    rw [hid]
    exact (FN N).add_mem h₁ h₂
  let q : Ambient →ₗ[ℂ] Ambient ⧸ FN N := (FN N).mkQ
  let pairs := (truncSet N).product (truncSet N)
  let pairTerm (p : (J →₀ ℕ) × (J →₀ ℕ)) :=
    q (truncTerm w a p.1 * truncTerm v b p.2)
  have htruncMem (I : J →₀ ℕ) : I ∈ truncSet N ↔ I.degree < N := by
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2
    · intro h
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Iic.mpr ?_, h⟩
      intro j
      change I j ≤ N
      exact (Finsupp.le_degree j I).trans h.le
  have hDegreeAdd (I L : J →₀ ℕ) : (I + L).degree = I.degree + L.degree := by
    rw [Finsupp.degree_eq_weight_one]
    exact map_add (Finsupp.weight (fun _ : J => (1 : ℕ))) I L
  have hPairsSum : q (truncSum w a N * truncSum v b N) = ∑ p ∈ pairs, pairTerm p := by
    dsimp only [truncSum, pairs, pairTerm]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_sum]
    exact (Finset.sum_product (truncSet N) (truncSet N)
      (fun p => q (truncTerm w a p.1 * truncTerm v b p.2))).symm
  have hPairHigh (p : (J →₀ ℕ) × (J →₀ ℕ)) (hp : p ∈ pairs)
      (hhigh : ¬ (p.1 + p.2).degree < N) : pairTerm p = 0 := by
    dsimp only [pairTerm, truncTerm]
    by_cases hI : ∀ j, ε j = 1 → p.1 j ≤ 1
    · by_cases hL : ∀ j, ε j = 1 → p.2 j ≤ 1
      · simp only [dite_eq_left hI, dite_eq_left hL]
        apply (Submodule.Quotient.mk_eq_zero (FN N)).2
        exact hMonoFN ⟨p.1, hI⟩ ⟨p.2, hL⟩ (a ⟨p.1, hI⟩) (b ⟨p.2, hL⟩)
          (by
            change N ≤ p.1.degree + p.2.degree
            rw [← hDegreeAdd p.1 p.2]
            exact Nat.le_of_not_gt hhigh)
      · simp only [dite_eq_right hL, mul_zero, map_zero]
    · simp only [dite_eq_right hI, zero_mul, map_zero]
  have hPairsLow : (∑ p ∈ pairs, pairTerm p) =
      ∑ K ∈ truncSet N, ∑ p ∈ pairs with p.1 + p.2 = K, pairTerm p := by
    rw [Finset.sum_fiberwise_eq_sum_filter]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    apply hPairHigh p hp
    intro hlow
    apply hnot
    exact Finset.mem_filter.mpr ⟨hp, (htruncMem _).2 hlow⟩
  have hConv (K : Index) :
      ((F.2.2.2.2.2 w v a b K : R) ⊗ₜ[ℂ] e K : Ambient) =
        ∑ I ∈ (Finset.Iic K.1).attach,
          truncTerm w a I.val * truncTerm v b (K.1 - I.val) := by
    change ((HodgeAtoms.signedCoefficientFamily 𝒜 d ε oddPieceZero degreeParity).2.2.2.2.2
      w v a b K : R) ⊗ₜ[ℂ] e K = _
    dsimp only [HodgeAtoms.signedCoefficientFamily]
    rw [Submodule.coe_sum, TensorProduct.sum_tmul]
    apply Finset.sum_congr rfl
    intro I hI
    have hle : I.val ≤ K.val := Finset.mem_Iic.mp I.property
    have hIa : ∀ j, ε j = 1 → I.val j ≤ 1 := fun j hj => (hle j).trans (K.2 j hj)
    have hLa : ∀ j, ε j = 1 → (K.val - I.val) j ≤ 1 := by
      intro j hj
      rw [Finsupp.tsub_apply]
      exact (Nat.sub_le _ _).trans (K.2 j hj)
    have hsum : I.val + (K.val - I.val) = K.val := add_tsub_cancel_of_le hle
    simp only [truncTerm, dite_eq_left hIa, dite_eq_left hLa]
    rw [Algebra.TensorProduct.tmul_mul_tmul,
      hProdSigned ⟨I.val, hIa⟩ ⟨K.val - I.val, hLa⟩ (by simpa only [hsum] using K.2),
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    congr 1
    exact (congrArg e (Subtype.ext hsum)).symm
  have hFiber (K : Index) (hKd : K.1.degree < N) :
      (∑ p ∈ pairs with p.1 + p.2 = K.1, pairTerm p) =
        q ((F.2.2.2.2.2 w v a b K : R) ⊗ₜ[ℂ] e K) := by
    rw [hConv, map_sum]
    symm
    refine Finset.sum_bij (fun I hI => (I.val, K.1 - I.val)) ?_ ?_ ?_ ?_
    · intro I hI
      have hle : I.val ≤ K.1 := Finset.mem_Iic.mp I.property
      have hLle : K.1 - I.val ≤ K.1 := tsub_le_self
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, add_tsub_cancel_of_le hle⟩
      · exact (htruncMem _).mpr ((Finsupp.degree_mono hle).trans_lt hKd)
      · exact (htruncMem _).mpr ((Finsupp.degree_mono hLle).trans_lt hKd)
    · intro I hI L hL hEq
      apply Subtype.ext
      exact congrArg Prod.fst hEq
    · intro p hp
      have hsum : p.1 + p.2 = K.1 := (Finset.mem_filter.mp hp).2
      have hle : p.1 ≤ K.1 := by rw [← hsum]; exact le_add_right le_rfl
      refine ⟨⟨p.1, Finset.mem_Iic.mpr hle⟩, Finset.mem_attach _ _, ?_⟩
      apply Prod.ext
      · rfl
      · change K.1 - p.1 = p.2
        rw [← hsum, add_tsub_cancel_left]
    · intro I hI
      rfl
  have hMatch (K : J →₀ ℕ) (hK : K ∈ truncSet N) :
      (∑ p ∈ pairs with p.1 + p.2 = K, pairTerm p) =
        q (truncTerm (w + v) (F.2.2.2.2.2 w v a b) K) := by
    by_cases haK : ∀ j, ε j = 1 → K j ≤ 1
    · simp only [truncTerm, dite_eq_left haK]
      exact hFiber ⟨K, haK⟩ ((htruncMem K).1 hK)
    · simp only [truncTerm, dite_eq_right haK, map_zero]
      apply Finset.sum_eq_zero
      intro p hp
      have hsum : p.1 + p.2 = K := (Finset.mem_filter.mp hp).2
      dsimp only [pairTerm, truncTerm]
      by_cases hI : ∀ j, ε j = 1 → p.1 j ≤ 1
      · by_cases hL : ∀ j, ε j = 1 → p.2 j ≤ 1
        · simp only [dite_eq_left hI, dite_eq_left hL]
          rw [Algebra.TensorProduct.tmul_mul_tmul,
            hProdZero ⟨p.1, hI⟩ ⟨p.2, hL⟩ (by simpa only [hsum] using haK),
            TensorProduct.tmul_zero, map_zero]
        · simp only [dite_eq_right hL, mul_zero, map_zero]
      · simp only [dite_eq_right hI, zero_mul, map_zero]
  by_cases hN : N = 0
  · subst N
    rw [hRepProduct, hΦ]
    simp [truncSum, truncSet]
  · rw [hRepProduct, hΦ]
    change q (truncSum w a N * truncSum v b N) =
      q (truncSum (w + v) (F.2.2.2.2.2 w v a b) N)
    rw [hPairsSum, hPairsLow]
    dsimp only [truncSum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro K hK
    exact hMatch K hK
