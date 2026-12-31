module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.coneBulkSuperParityMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import Mathlib.Algebra.MvPolynomial.PDeriv
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- The left bulk derivatives on the raw (uncompleted) cone-and-bulk algebra
`(K ⊗ ℂ[C]) ⊗ B`: zero on pure tensors from the first factor, Kronecker delta on the bulk
generators, and the parity-twisted product rule. -/
@[blueprint "laurent_cone_bulk_raw_left_derivative"]
theorem laurentConeBulkRawLeftDerivative_exists
    (K : Type) [CommRing K] [Algebra ℂ K]
    (C : Type) [AddCommMonoid C]
    (d : {a : ℕ // 0 < a} → ℕ) :
    ∃ D : {a : ℕ // 0 < a} →
        (TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
          (NatBulkSuperPolynomialAlgebra ℂ d)) →ₗ[ℂ]
        (TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
          (NatBulkSuperPolynomialAlgebra ℂ d)),
      (∀ j l, D j ((1 ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
          natBulkGenerator ℂ d l) = if j = l then 1 else 0) ∧
      (∀ j (x : TensorProduct ℂ K (AddMonoidAlgebra ℂ C)),
        D j (x ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d)) = 0) ∧
      (∀ j f g, D j (f * g) = D j f * g +
        (if Odd (d j) then
          TensorProduct.map LinearMap.id (natBulkSuperParityMap ℂ d) f else f) *
          D j g) := by
  classical
  have hbulk_even : ∀ (j : {n : ℕ // 0 < n}) (hj : Even (d j))
      (b1 b2 : NatBulkSuperPolynomialAlgebra ℂ d),
      TensorProduct.map
        ((MvPolynomial.pderiv (R := ℂ)
          (⟨j, hj⟩ : {a : {n : ℕ // 0 < n} // Even (d a)})) :
          MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ →ₗ[ℂ]
            MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
        LinearMap.id (b1 * b2)
      = TensorProduct.map
          ((MvPolynomial.pderiv (R := ℂ)
            (⟨j, hj⟩ : {a : {n : ℕ // 0 < n} // Even (d a)})) :
            MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ →ₗ[ℂ]
              MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
          LinearMap.id b1 * b2
        + b1 * TensorProduct.map
          ((MvPolynomial.pderiv (R := ℂ)
            (⟨j, hj⟩ : {a : {n : ℕ // 0 < n} // Even (d a)})) :
            MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ →ₗ[ℂ]
              MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
          LinearMap.id b2 := by
    intro j hj b1 b2
    induction b1 using TensorProduct.inductionOn with
    | tmul x y =>
        induction b2 using TensorProduct.inductionOn with
        | tmul x' y' =>
            simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
              LinearMap.id_apply, Derivation.coeFn_coe]
            rw [MvPolynomial.pderiv_mul, TensorProduct.add_tmul]
        | add b2 b2' ih1 ih2 =>
            simp only [mul_add, map_add, add_mul, ih1, ih2]
            abel
    | add b1 b1' ih1 ih2 =>
        simp only [add_mul, mul_add, map_add, ih1, ih2]
        abel
  have hbulk_odd : ∀ (j : {n : ℕ // 0 < n}) (ho : Odd (d j))
      (b1 b2 : NatBulkSuperPolynomialAlgebra ℂ d),
      TensorProduct.map LinearMap.id
        (CliffordAlgebra.contractLeft (Finsupp.lapply (⟨j, ho⟩ :
          {a : {n : ℕ // 0 < n} // Odd (d a)}))) (b1 * b2)
      = TensorProduct.map LinearMap.id
          (CliffordAlgebra.contractLeft (Finsupp.lapply (⟨j, ho⟩ :
            {a : {n : ℕ // 0 < n} // Odd (d a)}))) b1 * b2
        + natBulkSuperParityMap ℂ d b1 * TensorProduct.map LinearMap.id
          (CliffordAlgebra.contractLeft (Finsupp.lapply (⟨j, ho⟩ :
            {a : {n : ℕ // 0 < n} // Odd (d a)}))) b2 := by
    intro j ho b1 b2
    induction b1 using TensorProduct.inductionOn with
    | tmul x y =>
        induction b2 using TensorProduct.inductionOn with
        | tmul x' y' =>
            simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
              LinearMap.id_apply, natBulkSuperParityMap_tmul]
            rw [CliffordAlgebra.contractLeft_mul, TensorProduct.tmul_add]
        | add b2 b2' ih1 ih2 =>
            simp only [mul_add, map_add, add_mul, ih1, ih2]
            abel
    | add b1 b1' ih1 ih2 =>
        simp only [add_mul, mul_add, map_add, ih1, ih2]
        abel
  have hgen_of_even : ∀ (j : {n : ℕ // 0 < n}) (hj : Even (d j))
      (l : {n : ℕ // 0 < n}),
      TensorProduct.map
        ((MvPolynomial.pderiv (R := ℂ)
          (⟨j, hj⟩ : {a : {n : ℕ // 0 < n} // Even (d a)})) :
          MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ →ₗ[ℂ]
            MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
        LinearMap.id (natBulkGenerator ℂ d l) = if j = l then 1 else 0 := by
    intro j hj l
    by_cases hel : Even (d l)
    · rw [natBulkGenerator_of_even ℂ d l hel]
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, Derivation.coeFn_coe]
      by_cases h : j = l
      · subst h
        simp [MvPolynomial.pderiv_X, ← Algebra.TensorProduct.one_def]
      · have hne : (⟨l, hel⟩ : {a : {n : ℕ // 0 < n} // Even (d a)}) ≠
            ⟨j, hj⟩ := by
          intro hc
          exact h (Subtype.ext_iff.mp hc).symm
        simp [MvPolynomial.pderiv_X, hne, h]
    · have hol : Odd (d l) := Nat.not_even_iff_odd.mp hel
      rw [natBulkGenerator_of_odd ℂ d l hol]
      have hne : j ≠ l := by
        intro hc
        subst hc
        exact hel hj
      simp [TensorProduct.map_tmul, hne]
  have hgen_of_odd : ∀ (j : {n : ℕ // 0 < n}) (ho : Odd (d j))
      (l : {n : ℕ // 0 < n}),
      TensorProduct.map LinearMap.id
        (CliffordAlgebra.contractLeft (Finsupp.lapply (⟨j, ho⟩ :
          {a : {n : ℕ // 0 < n} // Odd (d a)})))
        (natBulkGenerator ℂ d l) = if j = l then 1 else 0 := by
    intro j ho l
    by_cases hel : Even (d l)
    · rw [natBulkGenerator_of_even ℂ d l hel]
      have hne : j ≠ l := by
        intro hc
        subst hc
        exact Nat.not_even_iff_odd.mpr ho hel
      simp only [TensorProduct.map_tmul, LinearMap.id_apply,
        CliffordAlgebra.contractLeft_one, TensorProduct.tmul_zero, if_neg hne]
    · have hol : Odd (d l) := Nat.not_even_iff_odd.mp hel
      rw [natBulkGenerator_of_odd ℂ d l hol]
      simp only [TensorProduct.map_tmul, LinearMap.id_apply,
        CliffordAlgebra.contractLeft_ι]
      by_cases h : j = l
      · subst h
        simp [← Algebra.TensorProduct.one_def]
      · have hne : (⟨l, hol⟩ : {a : {n : ℕ // 0 < n} // Odd (d a)}) ≠
            ⟨j, ho⟩ := by
          intro hc
          exact h (Subtype.ext_iff.mp hc).symm
        simp [hne, h]
  have hone_even : ∀ (j : {n : ℕ // 0 < n}) (hj : Even (d j)),
      TensorProduct.map
        ((MvPolynomial.pderiv (R := ℂ)
          (⟨j, hj⟩ : {a : {n : ℕ // 0 < n} // Even (d a)})) :
          MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ →ₗ[ℂ]
            MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
        LinearMap.id (1 : NatBulkSuperPolynomialAlgebra ℂ d) = 0 := by
    intro j hj
    simp [Algebra.TensorProduct.one_def, TensorProduct.map_tmul]
  have hone_odd : ∀ (j : {n : ℕ // 0 < n}) (ho : Odd (d j)),
      TensorProduct.map LinearMap.id
        (CliffordAlgebra.contractLeft (Finsupp.lapply (⟨j, ho⟩ :
          {a : {n : ℕ // 0 < n} // Odd (d a)})))
        (1 : NatBulkSuperPolynomialAlgebra ℂ d) = 0 := by
    intro j ho
    simp only [Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
      LinearMap.id_apply, CliffordAlgebra.contractLeft_one, TensorProduct.tmul_zero]
  refine ⟨fun j => TensorProduct.map LinearMap.id
    (if h : Even (d j) then
      TensorProduct.map
        ((MvPolynomial.pderiv (R := ℂ)
          (⟨j, h⟩ : {a : {n : ℕ // 0 < n} // Even (d a)})) :
          MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ →ₗ[ℂ]
            MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
        LinearMap.id
    else
      TensorProduct.map LinearMap.id
        (CliffordAlgebra.contractLeft
          (Finsupp.lapply (⟨j, Nat.not_even_iff_odd.mp h⟩ :
            {a : {n : ℕ // 0 < n} // Odd (d a)})))), ?_, ?_, ?_⟩
  · intro j l
    by_cases hj : Even (d j)
    · simp only [dif_pos hj, TensorProduct.map_tmul, LinearMap.id_apply,
        hgen_of_even j hj l]
      by_cases h : j = l
      · subst h
        simp [← Algebra.TensorProduct.one_def]
      · simp [h]
    · have ho : Odd (d j) := Nat.not_even_iff_odd.mp hj
      simp only [dif_neg hj, TensorProduct.map_tmul, LinearMap.id_apply,
        hgen_of_odd j ho l]
      by_cases h : j = l
      · subst h
        simp [← Algebra.TensorProduct.one_def]
      · simp [h]
  · intro j x
    by_cases hj : Even (d j)
    · simp only [dif_pos hj, TensorProduct.map_tmul, LinearMap.id_apply,
        hone_even j hj, TensorProduct.tmul_zero]
    · have ho : Odd (d j) := Nat.not_even_iff_odd.mp hj
      simp only [dif_neg hj, TensorProduct.map_tmul, LinearMap.id_apply,
        hone_odd j ho, TensorProduct.tmul_zero]
  · intro j f g
    letI : Ring (TensorProduct ℂ K (AddMonoidAlgebra ℂ C)) :=
      Algebra.TensorProduct.instRing
    letI : Algebra ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C)) :=
      Algebra.TensorProduct.instAlgebra
    letI : Ring (TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
        (NatBulkSuperPolynomialAlgebra ℂ d)) :=
      Algebra.TensorProduct.instRing
    letI : Algebra ℂ (TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
        (NatBulkSuperPolynomialAlgebra ℂ d)) :=
      Algebra.TensorProduct.instAlgebra
    by_cases hj : Even (d j)
    · have hno : ¬ Odd (d j) := by
        intro ho
        obtain ⟨a, ha⟩ := hj
        obtain ⟨b, hb⟩ := ho
        omega
      simp only [if_neg hno]
      induction f using TensorProduct.inductionOn with
      | tmul l1 b1 =>
          induction g using TensorProduct.inductionOn with
          | tmul l2 b2 =>
              simp only [dif_pos hj, Algebra.TensorProduct.tmul_mul_tmul,
                TensorProduct.map_tmul, LinearMap.id_apply]
              rw [hbulk_even j hj b1 b2]
              simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_add]
          | add g g' ih1 ih2 =>
              rw [mul_add, map_add, ih1, ih2, map_add, mul_add, mul_add]
              abel
      | add f f' ih1 ih2 =>
          rw [add_mul, map_add, ih1, ih2, map_add, add_mul, add_mul]
          abel
    · have ho : Odd (d j) := Nat.not_even_iff_odd.mp hj
      simp only [if_pos ho]
      induction f using TensorProduct.inductionOn with
      | tmul l1 b1 =>
          induction g using TensorProduct.inductionOn with
          | tmul l2 b2 =>
              simp only [dif_neg hj, Algebra.TensorProduct.tmul_mul_tmul,
                TensorProduct.map_tmul, LinearMap.id_apply]
              rw [hbulk_odd j ho b1 b2]
              simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_add]
          | add g g' ih1 ih2 =>
              rw [mul_add, map_add, ih1, ih2, map_add, mul_add, mul_add]
              abel
      | add f f' ih1 ih2 =>
          rw [add_mul, map_add, ih1, ih2, map_add, map_add, add_mul, add_mul]
          abel

end HodgeAtoms
