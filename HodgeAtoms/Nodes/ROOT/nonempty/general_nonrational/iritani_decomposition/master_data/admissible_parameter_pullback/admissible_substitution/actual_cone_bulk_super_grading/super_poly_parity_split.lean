module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.super_poly_bulk_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

/-- Parity splitting, multiplicativity, Koszul sign rule, filtration compatibility, and canonical
generator bidegree on the countable superpolynomial algebra
`SuperPoly = MvPolynomial E R ⊗_R ExteriorAlgebra R (O →₀ R)`. -/
@[blueprint "super_poly_parity_split"]
theorem superPoly_parity_split
    {R : Type} [CommRing R] (d : {a : ℕ // 0 < a} → ℕ) :
    let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
    let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
    let SuperPoly : Type := TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))
    letI : Ring SuperPoly := Algebra.TensorProduct.instRing
    letI : Algebra R SuperPoly := Algebra.TensorProduct.instAlgebra
    let H := CountableSuperPolynomialAlgebra.homogeneousComponent R d
    let parityB (p : ZMod 2) : Submodule R SuperPoly := ⨆ w : ℤ, H (w, p)
    let GBw (w : ℤ) : Submodule R SuperPoly := ⨆ p : ZMod 2, H (w, p)
    ∃ πB : ZMod 2 → (SuperPoly →ₗ[R] SuperPoly),
      (∀ b : SuperPoly, πB 0 b + πB 1 b = b) ∧
      (∀ (p₁ p₂ : ZMod 2) (b : SuperPoly), πB p₁ (πB p₂ b) = if p₁ = p₂ then πB p₁ b else 0) ∧
      (∀ (p : ZMod 2) (b : SuperPoly), πB p b ∈ parityB p) ∧
      (∀ (p : ZMod 2) (b : SuperPoly), b ∈ parityB p → πB p b = b) ∧
      (∀ (p : ZMod 2) (w : ℤ) (b : SuperPoly), b ∈ GBw w → πB p b ∈ GBw w) ∧
      (∀ (p : ZMod 2) (n : ℕ) (b : SuperPoly),
        b ∈ (superPolyBulkFiltration R d).1 n → πB p b ∈ (superPolyBulkFiltration R d).1 n) ∧
      ((1 : SuperPoly) ∈ parityB 0) ∧
      (∀ (p₁ p₂ : ZMod 2) {b₁ b₂ : SuperPoly},
        b₁ ∈ parityB p₁ → b₂ ∈ parityB p₂ → b₁ * b₂ ∈ parityB (p₁ + p₂)) ∧
      (∀ (p₁ p₂ : ZMod 2) {b₁ b₂ : SuperPoly},
        b₁ ∈ parityB p₁ → b₂ ∈ parityB p₂ →
          b₁ * b₂ = if p₁ = 1 ∧ p₂ = 1 then -(b₂ * b₁) else b₂ * b₁) ∧
      (∀ k : {a : ℕ // 0 < a},
        natBulkGenerator R d k ∈ H (2 - (d k : ℤ), (d k : ZMod 2))) := by
  classical
  intro E O SuperPoly H parityB GBw
  letI : Ring SuperPoly := Algebra.TensorProduct.instRing
  letI : Algebra R SuperPoly := Algebra.TensorProduct.instAlgebra
  let B : Module.Basis ((E →₀ ℕ) × Finset O) R SuperPoly :=
    (MvPolynomial.basisMonomials E R).tensorProduct
      (Finsupp.basisSingleOne (R := R) (ι := O)).ExteriorAlgebra
  let degB := CountableSuperPolynomialAlgebra.monomialBidegree d
  let πB (p : ZMod 2) : SuperPoly →ₗ[R] SuperPoly :=
    B.constr R fun m => if (m.2.card : ZMod 2) = p then B m else 0
  have hπB_basis : ∀ (p : ZMod 2) (m : (E →₀ ℕ) × Finset O),
      πB p (B m) = if (m.2.card : ZMod 2) = p then B m else 0 :=
    fun p m => B.constr_basis R _ m
  have hπB_add : ∀ b : SuperPoly, πB 0 b + πB 1 b = b := by
    have hlin : πB 0 + πB 1 = LinearMap.id := by
      apply B.ext; intro m
      simp only [LinearMap.add_apply, LinearMap.id_apply, hπB_basis]
      generalize (m.2.card : ZMod 2) = r
      fin_cases r
      · change (if (0 : ZMod 2) = 0 then B m else 0) +
            (if (0 : ZMod 2) = 1 then B m else 0) = B m
        rw [ite_eq_left rfl, ite_eq_right zero_ne_one, add_zero]
      · change (if (1 : ZMod 2) = 0 then B m else 0) +
            (if (1 : ZMod 2) = 1 then B m else 0) = B m
        rw [ite_eq_right one_ne_zero, ite_eq_left rfl, zero_add]
    intro b
    exact LinearMap.congr_fun hlin b
  have hπB_idem : ∀ (p₁ p₂ : ZMod 2) (b : SuperPoly),
      πB p₁ (πB p₂ b) = if p₁ = p₂ then πB p₁ b else 0 := by
    intro p₁ p₂
    have hlin : (πB p₁).comp (πB p₂) = if p₁ = p₂ then πB p₁ else 0 := by
      apply B.ext; intro m
      simp only [LinearMap.comp_apply, hπB_basis]
      by_cases hm : (m.2.card : ZMod 2) = p₂
      · rw [ite_eq_left hm, hπB_basis, hm]
        by_cases hp : p₁ = p₂
        · subst hp; simp [hπB_basis, hm]
        · rw [ite_eq_right hp, ite_eq_right (Ne.symm hp), LinearMap.zero_apply]
      · rw [ite_eq_right hm, map_zero]
        by_cases hp : p₁ = p₂
        · subst hp; simp [hπB_basis, hm]
        · rw [ite_eq_right hp, LinearMap.zero_apply]
    intro b
    have h := LinearMap.congr_fun hlin b
    split_ifs at h ⊢ <;> simpa [LinearMap.comp_apply] using h
  have hπB_repr : ∀ (p : ZMod 2) (b : SuperPoly) (m : (E →₀ ℕ) × Finset O),
      B.repr (πB p b) m = if (m.2.card : ZMod 2) = p then B.repr b m else 0 := by
    intro p b m
    have hlin : (Finsupp.lapply m).comp (B.repr.toLinearMap.comp (πB p)) =
        if (m.2.card : ZMod 2) = p then (Finsupp.lapply m).comp B.repr.toLinearMap else 0 := by
      apply B.ext; intro m'
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, hπB_basis]
      by_cases hm' : (m'.2.card : ZMod 2) = p
      · rw [ite_eq_left hm', B.repr_self, Finsupp.single_apply]
        by_cases hm : (m.2.card : ZMod 2) = p
        · rw [ite_eq_left hm, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
            B.repr_self, Finsupp.single_apply]
        · rw [ite_eq_right hm, LinearMap.zero_apply, ite_eq_right]
          intro heq; subst heq; exact hm hm'
      · rw [ite_eq_right hm', map_zero, Finsupp.zero_apply]
        by_cases hm : (m.2.card : ZMod 2) = p
        · rw [ite_eq_left hm, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
            B.repr_self, Finsupp.single_apply, ite_eq_right]
          intro heq; subst heq; exact hm' hm
        · rw [ite_eq_right hm, LinearMap.zero_apply]
    have h := LinearMap.congr_fun hlin b
    split_ifs at h ⊢ <;> simpa [LinearMap.comp_apply] using h
  have hπB_mem_parityB : ∀ (p : ZMod 2) (b : SuperPoly), πB p b ∈ parityB p := by
    intro p b
    have htop : b ∈ Submodule.span R (Set.range B) := by rw [B.span_eq]; trivial
    refine Submodule.span_induction
      (p := fun x _ => πB p x ∈ parityB p) ?_ ?_ ?_ ?_ htop
    · rintro _ ⟨m, rfl⟩
      rw [hπB_basis]
      split_ifs with hm
      · refine (le_iSup (fun w : ℤ => H (w, p)) (degB m).1) ?_
        have hdeg : degB m = ((degB m).1, p) := Prod.ext rfl hm
        exact Submodule.subset_span ⟨m, hdeg, rfl⟩
      · exact (parityB p).zero_mem
    · rw [map_zero]; exact (parityB p).zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact (parityB p).add_mem hx hy
    · intro r x _ hx; rw [map_smul]; exact (parityB p).smul_mem r hx
  have hπB_of_mem_parityB : ∀ (p : ZMod 2) (b : SuperPoly), b ∈ parityB p → πB p b = b := by
    intro p b hb
    refine Submodule.iSup_induction (fun w : ℤ => H (w, p))
      (motive := fun x => πB p x = x) hb ?_ (map_zero _) (fun x y hx hy => by rw [map_add, hx, hy])
    intro w x hx
    refine Submodule.span_induction (p := fun y _ => πB p y = y) ?_ (map_zero _)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb])
      (fun r a _ ha => by rw [map_smul, ha]) hx
    rintro _ ⟨m, hm, rfl⟩
    have hm' : (m.2.card : ZMod 2) = p := congrArg Prod.snd hm
    change πB p (B m) = B m
    rw [hπB_basis, ite_eq_left hm']
  have hπB_GB : ∀ (p : ZMod 2) (w : ℤ) (b : SuperPoly), b ∈ GBw w → πB p b ∈ GBw w := by
    intro p w b hb
    refine Submodule.iSup_induction (fun q : ZMod 2 => H (w, q))
      (motive := fun x => πB p x ∈ GBw w) hb ?_ (by rw [map_zero]; exact (GBw w).zero_mem)
      (fun x y hx hy => by rw [map_add]; exact (GBw w).add_mem hx hy)
    intro q x hx
    refine Submodule.span_induction (p := fun y _ => πB p y ∈ GBw w) ?_
      (by rw [map_zero]; exact (GBw w).zero_mem)
      (fun a b _ _ ha hb => by rw [map_add]; exact (GBw w).add_mem ha hb)
      (fun r a _ ha => by rw [map_smul]; exact (GBw w).smul_mem r ha) hx
    rintro _ ⟨m, hm, rfl⟩
    rw [hπB_basis]
    split_ifs
    · exact (le_iSup (fun r : ZMod 2 => H (w, r)) q) (Submodule.subset_span ⟨m, hm, rfl⟩)
    · exact (GBw w).zero_mem
  have hπB_JB : ∀ (p : ZMod 2) (n : ℕ) (b : SuperPoly),
      b ∈ (superPolyBulkFiltration R d).1 n → πB p b ∈ (superPolyBulkFiltration R d).1 n := by
    intro p n b hb
    have hiff := (superPolyBulkFiltration R d).2.2.2.2.2.2.2.2 n
    rw [hiff] at hb ⊢
    intro mb hmb
    rw [hπB_repr]
    split_ifs
    · exact hb mb hmb
    · rfl
  have hB_apply : ∀ m : (E →₀ ℕ) × Finset O,
      B m = (MvPolynomial.monomial m.1 (1 : R)) ⊗ₜ[R]
        (Finsupp.basisSingleOne (R := R) (ι := O)).ExteriorAlgebra m.2 := by
    intro m
    exact (Module.Basis.tensorProduct_apply' (MvPolynomial.basisMonomials E R)
      (Finsupp.basisSingleOne (R := R) (ι := O)).ExteriorAlgebra m).trans
      (by rw [MvPolynomial.coe_basisMonomials])
  have hExt_empty : (Finsupp.basisSingleOne (R := R) (ι := O)).ExteriorAlgebra ∅ = 1 := by
    rw [ExteriorAlgebra.basis_apply_ofCard (s_card := Finset.card_empty)]
    simp [ExteriorAlgebra.ιMulti_family]
  have hB1 : B (0, ∅) = 1 := by
    rw [hB_apply, hExt_empty]
    change MvPolynomial.monomial 0 (1 : R) ⊗ₜ[R] (1 : ExteriorAlgebra R (O →₀ R)) =
      (1 : MvPolynomial E R) ⊗ₜ[R] (1 : ExteriorAlgebra R (O →₀ R))
    rw [MvPolynomial.monomial_zero', map_one]
  have hparityB_one : (1 : SuperPoly) ∈ parityB 0 := by
    rw [← hB1]
    exact (le_iSup (fun w : ℤ => H (w, 0)) 0)
      (Submodule.subset_span ⟨(0, ∅), by simp [CountableSuperPolynomialAlgebra.monomialBidegree], rfl⟩)
  have hparityB_eq_span : ∀ p : ZMod 2,
      parityB p = Submodule.span R (B '' {m | (m.2.card : ZMod 2) = p}) := by
    intro p
    apply le_antisymm
    · refine iSup_le fun w => Submodule.span_mono (Set.image_mono fun m hm => congrArg Prod.snd hm)
    · rw [Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      exact (le_iSup (fun w : ℤ => H (w, p)) (degB m).1)
        (Submodule.subset_span ⟨m, Prod.ext rfl hm, rfl⟩)
  have hsmul : ∀ (c : ℤˣ) (a : MvPolynomial E R) (b : ExteriorAlgebra R (O →₀ R)),
      a ⊗ₜ[R] (c • b) = c • (a ⊗ₜ[R] b : SuperPoly) := by
    intro c a b
    rcases Int.units_eq_one_or c with rfl | rfl
    · simp
    · simp [TensorProduct.tmul_neg]
  have hmul_disjoint : ∀ m n : (E →₀ ℕ) × Finset O, Disjoint m.2 n.2 →
      ∃ c : ℤˣ, B m * B n = c • B (m.1 + n.1, m.2 ∪ n.2) := by
    intro m n h
    let s : Set.powersetCard O m.2.card := ⟨m.2, rfl⟩
    let t : Set.powersetCard O n.2.card := ⟨n.2, rfl⟩
    have hd : Disjoint s.val t.val := h
    refine ⟨(Set.powersetCard.permOfDisjoint hd).sign, ?_⟩
    rw [hB_apply m, hB_apply n, hB_apply (m.1 + n.1, m.2 ∪ n.2)]
    rw [Algebra.TensorProduct.tmul_mul_tmul, MvPolynomial.monomial_mul_monomial, one_mul,
      ExteriorAlgebra.basis_mul_of_disjoint (Finsupp.basisSingleOne (R := R)) s t hd, hsmul]
    congr 2; congr 1; exact Finset.disjUnion_eq_union m.2 n.2 h
  have hmul_nondisjoint : ∀ m n : (E →₀ ℕ) × Finset O, ¬Disjoint m.2 n.2 → B m * B n = 0 := by
    intro m n h
    let s : Set.powersetCard O m.2.card := ⟨m.2, rfl⟩
    let t : Set.powersetCard O n.2.card := ⟨n.2, rfl⟩
    rw [hB_apply m, hB_apply n, Algebra.TensorProduct.tmul_mul_tmul]
    rw [ExteriorAlgebra.basis_mul_of_not_disjoint (Finsupp.basisSingleOne (R := R)) s t h]
    exact TensorProduct.tmul_zero _ _
  have hparityB_mul : ∀ (p₁ p₂ : ZMod 2) {b₁ b₂ : SuperPoly},
      b₁ ∈ parityB p₁ → b₂ ∈ parityB p₂ → b₁ * b₂ ∈ parityB (p₁ + p₂) := by
    intro p₁ p₂ b₁ b₂ h₁ h₂
    rw [hparityB_eq_span p₁] at h₁
    rw [hparityB_eq_span p₂] at h₂
    rw [hparityB_eq_span (p₁ + p₂)]
    refine Submodule.span_induction₂
      (p := fun a b _ _ => a * b ∈ Submodule.span R (B '' {m | (m.2.card : ZMod 2) = p₁ + p₂}))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ h₁ h₂
    · rintro _ _ ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩
      by_cases hd : Disjoint m.2 n.2
      · obtain ⟨c, hc⟩ := hmul_disjoint m n hd
        rw [hc]
        apply (Submodule.span R (B '' {k | (k.2.card : ZMod 2) = p₁ + p₂})).smul_of_tower_mem c
        refine Submodule.subset_span ⟨(m.1 + n.1, m.2 ∪ n.2), ?_, rfl⟩
        change ((m.2 ∪ n.2).card : ZMod 2) = p₁ + p₂
        rw [Finset.card_union_of_disjoint hd, Nat.cast_add, hm, hn]
      · rw [hmul_nondisjoint m n hd]; exact Submodule.zero_mem _
    · intro a _; rw [zero_mul]; exact Submodule.zero_mem _
    · intro a _; rw [mul_zero]; exact Submodule.zero_mem _
    · intro a b c _ _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
    · intro a b c _ _ _ hb hc; rw [mul_add]; exact Submodule.add_mem _ hb hc
    · intro r a b _ _ h; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
    · intro r a b _ _ h; rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
  have hmul_comm_basis : ∀ m n : (E →₀ ℕ) × Finset O,
      B m * B n = ((-1 : ℤˣ) ^ (n.2.card * m.2.card)) • (B n * B m) := by
    intro m n
    rw [hB_apply m, hB_apply n, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul]
    simp only [ExteriorAlgebra.basis_apply, ExteriorAlgebra.ιMulti_family]
    rw [ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm, hsmul]
    congr 2; exact mul_comm _ _
  have hkoszul : ∀ (a : SuperPoly) (m n : ℕ),
      ((-1 : ℤˣ) ^ (n * m)) • a = if (m : ZMod 2) = 1 ∧ (n : ZMod 2) = 1 then -a else a := by
    intro a m n
    simp only [ZMod.natCast_eq_one_iff_odd]
    by_cases hm : Odd m
    · by_cases hn : Odd n
      · rw [ite_eq_left ⟨hm, hn⟩, (hn.mul hm).neg_one_pow]; simp
      · rw [ite_eq_right (by tauto), ((Nat.not_odd_iff_even.mp hn).mul_right m).neg_one_pow]; simp
    · rw [ite_eq_right (by tauto), ((Nat.not_odd_iff_even.mp hm).mul_left n).neg_one_pow]; simp
  have hparityB_comm : ∀ (p₁ p₂ : ZMod 2) {b₁ b₂ : SuperPoly},
      b₁ ∈ parityB p₁ → b₂ ∈ parityB p₂ →
        b₁ * b₂ = if p₁ = 1 ∧ p₂ = 1 then -(b₂ * b₁) else b₂ * b₁ := by
    intro p₁ p₂ b₁ b₂ h₁ h₂
    rw [hparityB_eq_span p₁] at h₁
    rw [hparityB_eq_span p₂] at h₂
    refine Submodule.span_induction₂
      (p := fun a b _ _ => a * b = if p₁ = 1 ∧ p₂ = 1 then -(b * a) else b * a)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ h₁ h₂
    · rintro _ _ ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩
      rw [hmul_comm_basis, hkoszul]
      have hm' : (m.2.card : ZMod 2) = p₁ := hm
      have hn' : (n.2.card : ZMod 2) = p₂ := hn
      rw [hm', hn']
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
  have hnatBulk_mem_H : ∀ k : {a : ℕ // 0 < a},
      natBulkGenerator R d k ∈ H (2 - (d k : ℤ), (d k : ZMod 2)) := by
    intro k
    let D : Type := {a : ℕ // 0 < a}
    let EI : Type := {a : D // Even ((d a : ℤ))}
    let OI : Type := {a : D // Odd ((d a : ℤ))}
    let eE : EI ≃ E := (Equiv.refl D).subtypeEquiv (fun a => Int.even_natCast (d a))
    let eO : OI ≃ O := (Equiv.refl D).subtypeEquiv (fun a => Int.odd_natCast (d a))
    by_cases h : Even (d k)
    · have hZ : Even ((d k : ℤ)) := (Int.even_natCast (d k)).2 h
      have hsubE : eE ⟨k, hZ⟩ = (⟨k, h⟩ : E) := Subtype.ext rfl
      have hgen : natBulkGenerator R d k = B (Finsupp.single ⟨k, h⟩ 1, ∅) := by
        calc natBulkGenerator R d k = MvPolynomial.X ⟨k, h⟩ ⊗ₜ[R] 1 := by
              simp [natBulkGenerator_def, Algebra.TensorProduct.map_tmul, HodgeAtoms.bulkGenerator_def, h,
                MvPolynomial.renameEquiv_apply, Int.even_natCast]
              rfl
          _ = B (Finsupp.single ⟨k, h⟩ 1, ∅) := by
              rw [hB_apply, hExt_empty]
              rfl
      rw [hgen]
      exact Submodule.subset_span ⟨_, by
        simp [CountableSuperPolynomialAlgebra.monomialBidegree_def, h.natCast_zmod_two], rfl⟩
    · have ho : Odd (d k) := Nat.not_even_iff_odd.mp h
      have hZ : Odd ((d k : ℤ)) := (Int.odd_natCast (d k)).2 ho
      have hsubO : eO ⟨k, hZ⟩ = (⟨k, ho⟩ : O) := Subtype.ext rfl
      have hgen : natBulkGenerator R d k = B (0, {⟨k, ho⟩}) := by
        calc natBulkGenerator R d k = 1 ⊗ₜ[R] ExteriorAlgebra.ι R (Finsupp.single ⟨k, ho⟩ 1) := by
              simp [natBulkGenerator_def, Algebra.TensorProduct.map_tmul, HodgeAtoms.bulkGenerator_def, h,
                Int.even_natCast]
              rfl
          _ = B (0, {⟨k, ho⟩}) := by
              rw [hB_apply, MvPolynomial.monomial_zero', map_one,
                ExteriorAlgebra.basis_apply_ofCard (s_card := Finset.card_singleton _)]
              simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_succ_apply,
                ExteriorAlgebra.ιMulti_zero_apply, mul_one, Function.comp_apply]
              congr 1
              have ha : (Set.powersetCard.ofFinEmbEquiv.symm
                  (Set.powersetCard.ofCard (Finset.card_singleton (⟨k, ho⟩ : O)))) 0 =
                    (⟨k, ho⟩ : O) := by
                apply Finset.mem_singleton.mp
                exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
                  (Set.powersetCard.ofCard (Finset.card_singleton (⟨k, ho⟩ : O))) _).mp ⟨0, rfl⟩
              simp [ha]
      rw [hgen]
      exact Submodule.subset_span ⟨_, by
        simp [CountableSuperPolynomialAlgebra.monomialBidegree_def, ho.natCast_zmod_two], rfl⟩
  exact ⟨πB, hπB_add, hπB_idem, hπB_mem_parityB, hπB_of_mem_parityB, hπB_GB, hπB_JB,
    hparityB_one, hparityB_mul, hparityB_comm, hnatBulk_mem_H⟩

end HodgeAtoms.BlowupCoefficientRings
