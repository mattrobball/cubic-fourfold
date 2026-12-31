module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.cone_bulk_raw_polynomial_generators
public import Mathlib.Algebra.Polynomial.AlgebraMap

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- The raw polynomial generators generate the full tensor algebra. -/
@[blueprint "cone_bulk_polynomial_generators_adjoin"]
theorem coneBulkPolynomialGeneratorsAdjoin
    (R : Type*) [CommRing R] (M : Type*) [AddCommMonoid M]
    {J : Type*} (d : J → ℕ) :
    Algebra.adjoin R (coneBulkRawPolynomialGenerators R M d) = ⊤ := by
  let E := {j : J // Even (d j)}
  let O := {j : J // Odd (d j)}
  let SuperPoly := TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))
  letI : Ring SuperPoly := Algebra.TensorProduct.instRing
  letI : Algebra R SuperPoly := Algebra.TensorProduct.instAlgebra
  let SM := TensorProduct R (Polynomial R) (AddMonoidAlgebra R M)
  letI : Ring SM := Algebra.TensorProduct.instRing
  letI : Algebra R SM := Algebra.TensorProduct.instAlgebra
  let P := TensorProduct R SM SuperPoly
  letI : Ring P := Algebra.TensorProduct.instRing
  letI : Algebra R P := Algebra.TensorProduct.instAlgebra
  let zP : P := (Polynomial.X ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : SuperPoly)
  let QP : M → P := fun c =>
    ((1 : Polynomial R) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] (1 : SuperPoly)
  let bP : J → P := fun j =>
    ((1 : Polynomial R) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d j
  let S : Subalgebra R P := Algebra.adjoin R (coneBulkRawPolynomialGenerators R M d)
  have hgen_eq : coneBulkRawPolynomialGenerators R M d = {zP} ∪ Set.range QP ∪ Set.range bP := by
    rfl
  have hz_mem : zP ∈ S := by
    have h : zP ∈ Algebra.adjoin R ({zP} ∪ Set.range QP ∪ Set.range bP) :=
      Algebra.subset_adjoin (Or.inl (Or.inl (Set.mem_singleton _)))
    rwa [← hgen_eq] at h
  have hQ_mem : ∀ c : M, QP c ∈ S := fun c => by
    have h : QP c ∈ Algebra.adjoin R ({zP} ∪ Set.range QP ∪ Set.range bP) :=
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨c, rfl⟩))
    rwa [← hgen_eq] at h
  have hb_mem : ∀ j : J, bP j ∈ S := fun j => by
    have h : bP j ∈ Algebra.adjoin R ({zP} ∪ Set.range QP ∪ Set.range bP) :=
      Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
    rwa [← hgen_eq] at h
  have hpoly_mem : ∀ s : Polynomial R,
      (s ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : SuperPoly) ∈ S := by
    intro s
    refine Polynomial.induction_on' s ?_ ?_
    · intro p q hp hq
      have h1 : ((p + q) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : SuperPoly) =
          ((p ⊗ₜ[R] 1) ⊗ₜ[R] 1) + ((q ⊗ₜ[R] 1) ⊗ₜ[R] 1) := by
        simp [TensorProduct.add_tmul]
      rw [h1]
      exact S.add_mem hp hq
    · intro n r
      have h1 : (Polynomial.monomial n r ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : SuperPoly) =
          r • zP ^ n := by
        induction n with
        | zero =>
          rw [pow_zero, Polynomial.monomial_zero_left, Polynomial.C_eq_algebraMap,
            Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul',
            ← TensorProduct.smul_tmul']
          rfl
        | succ k ih =>
          rw [pow_succ, ← smul_mul_assoc, ← ih]
          dsimp only [zP]
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, mul_one, Polynomial.monomial_mul_X]
      rw [h1]
      exact S.smul_mem (S.pow_mem hz_mem n) r
  have hmon_mem : ∀ m : AddMonoidAlgebra R M,
      ((1 : Polynomial R) ⊗ₜ[R] m) ⊗ₜ[R] (1 : SuperPoly) ∈ S := by
    intro m
    refine AddMonoidAlgebra.induction_linear m ?_ ?_ ?_
    · simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul]
      exact S.zero_mem
    · intro f g hf hg
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul]
      exact S.add_mem hf hg
    · intro c r
      have h1 : AddMonoidAlgebra.single c r = r • AddMonoidAlgebra.single c (1 : R) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [h1, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
      exact S.smul_mem (hQ_mem c) r
  have heven_gen : ∀ e : E,
      natBulkGenerator R d e.1 = MvPolynomial.X e ⊗ₜ[R] (1 : ExteriorAlgebra R (O →₀ R)) := by
    intro e
    unfold natBulkGenerator bulkGenerator
    have he : Even ((d e.1 : ℤ)) := (Int.even_natCast (d e.1)).mpr e.2
    simp only [he, dite_true, Algebra.TensorProduct.map_tmul, map_one]
    congr 1
    simp [MvPolynomial.renameEquiv]
    rfl
  have hodd_gen : ∀ o : O,
      natBulkGenerator R d o.1 =
        (1 : MvPolynomial E R) ⊗ₜ[R] ExteriorAlgebra.ι R (Finsupp.single o (1 : R)) := by
    intro o
    unfold natBulkGenerator bulkGenerator
    have ho : ¬ Even ((d o.1 : ℤ)) := Int.not_even_iff_odd.mpr ((Int.odd_natCast (d o.1)).mpr o.2)
    simp only [ho, dite_false, Algebra.TensorProduct.map_tmul, map_one]
    congr 1
    simp [ExteriorAlgebra.map_apply_ι]
    rfl
  have hmv_mem : ∀ q : MvPolynomial E R,
      ((1 : Polynomial R) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
        (q ⊗ₜ[R] (1 : ExteriorAlgebra R (O →₀ R))) ∈ S := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r =>
      have h1 : (((1 : Polynomial R) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
          (MvPolynomial.C r ⊗ₜ[R] (1 : ExteriorAlgebra R (O →₀ R)))) =
          algebraMap R P r := by
        rw [Algebra.algebraMap_eq_smul_one, MvPolynomial.C_eq_smul_one,
          ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
        rfl
      rw [h1]
      exact S.algebraMap_mem r
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]
      exact S.add_mem hp₁ hp₂
    | mul_X p e hp =>
      have hmul : (((1 : Polynomial R) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
          ((p * MvPolynomial.X e) ⊗ₜ[R] (1 : ExteriorAlgebra R (O →₀ R)))) =
          (((1 : Polynomial R) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
            (p ⊗ₜ[R] (1 : ExteriorAlgebra R (O →₀ R)))) * bP e.1 := by
        dsimp only [bP]
        rw [heven_gen e, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, mul_one, mul_one]
      rw [hmul]
      exact S.mul_mem hp (hb_mem e.1)
  have hext_mem : ∀ ξ : ExteriorAlgebra R (O →₀ R),
      ((1 : Polynomial R) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
        ((1 : MvPolynomial E R) ⊗ₜ[R] ξ) ∈ S := by
    intro ξ
    induction ξ using ExteriorAlgebra.induction with
    | algebraMap r =>
      have h1 : (((1 : Polynomial R) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
          ((1 : MvPolynomial E R) ⊗ₜ[R] algebraMap R (ExteriorAlgebra R (O →₀ R)) r)) =
          algebraMap R P r := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.tmul_smul, TensorProduct.tmul_smul]
        rfl
      rw [h1]
      exact S.algebraMap_mem r
    | ι v =>
      refine Finsupp.induction_linear v ?_ ?_ ?_
      · simp only [map_zero, TensorProduct.tmul_zero]
        exact S.zero_mem
      · intro v₁ v₂ hv₁ hv₂
        simp only [map_add, TensorProduct.tmul_add]
        exact S.add_mem hv₁ hv₂
      · intro o r
        have h1 : Finsupp.single o r = r • Finsupp.single o (1 : R) := by
          simp [Finsupp.smul_single]
        rw [h1, map_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
        rw [← hodd_gen o]
        exact S.smul_mem (hb_mem o.1) r
    | mul a b ha hb =>
      have hmul : (((1 : Polynomial R) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
          ((1 : MvPolynomial E R) ⊗ₜ[R] (a * b))) =
          (((1 : Polynomial R) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
            ((1 : MvPolynomial E R) ⊗ₜ[R] a)) *
          (((1 : Polynomial R) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
            ((1 : MvPolynomial E R) ⊗ₜ[R] b)) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hmul]
      exact S.mul_mem ha hb
    | add a b ha hb =>
      simp only [TensorProduct.tmul_add]
      exact S.add_mem ha hb
  rw [eq_top_iff]
  intro x hx
  clear hx
  change x ∈ S
  induction x using TensorProduct.inductionOn with
  | tmul sm b =>
    induction sm using TensorProduct.inductionOn with
    | tmul s m =>
      induction b using TensorProduct.inductionOn with
      | tmul q ξ =>
        have hfac : ((s ⊗ₜ[R] m) ⊗ₜ[R] (q ⊗ₜ[R] ξ)) =
            ((s ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : SuperPoly)) *
            (((1 : Polynomial R) ⊗ₜ[R] m) ⊗ₜ[R] (1 : SuperPoly)) *
            (((1 : Polynomial R) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
              (q ⊗ₜ[R] (1 : ExteriorAlgebra R (O →₀ R)))) *
            (((1 : Polynomial R) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
              ((1 : MvPolynomial E R) ⊗ₜ[R] ξ)) := by
          simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [hfac]
        exact S.mul_mem (S.mul_mem (S.mul_mem (hpoly_mem s) (hmon_mem m)) (hmv_mem q))
          (hext_mem ξ)
      | add b₁ b₂ hb₁ hb₂ =>
        simp only [TensorProduct.tmul_add]; exact S.add_mem hb₁ hb₂
    | add sm₁ sm₂ h₁ h₂ =>
      simp only [TensorProduct.add_tmul]; exact S.add_mem h₁ h₂
  | add x₁ x₂ h₁ h₂ => exact S.add_mem h₁ h₂

end HodgeAtoms
